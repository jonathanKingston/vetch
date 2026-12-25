use rapier2d::prelude::*;
const MAX: usize=600;
struct World {
    physics: PhysicsPipeline, islands: IslandManager, broad: BroadPhaseMultiSap,
    narrow: NarrowPhase, bodies: RigidBodySet, colliders: ColliderSet,
    impulse: ImpulseJointSet, multi: MultibodyJointSet, ccd: CCDSolver,
    balls: Vec<RigidBodyHandle>,
}
static mut WORLD: Option<World> = None;
static mut POSITIONS: [f32; MAX * 2] = [0.; MAX*2];
#[no_mangle]
pub extern "C" fn positions()->*const f32 { std::ptr::addr_of!(POSITIONS).cast() }
#[no_mangle]
pub extern "C" fn reset(){
    let mut w=World { physics: PhysicsPipeline::new(), islands: IslandManager::new(), broad: BroadPhaseMultiSap::new(),
      narrow:NarrowPhase::new(), bodies:RigidBodySet::new(), colliders:ColliderSet::new(),
      impulse:ImpulseJointSet::new(), multi:MultibodyJointSet::new(), ccd:CCDSolver::new(), balls:Vec::new() };
    for row in 0..9 {
        for col in 0..(row+3) {
            let y=2.9 + row as f32 * 0.71;
            let x=8.0 + (col as f32-(row+2) as f32/2.0)*1.19;
            w.colliders.insert(ColliderBuilder::ball(0.115).translation(vector![x,y]).restitution(0.65));
        }
    }
    for (x,y,hx,hy) in [(0.,6.,0.13,6.),(16.,6.,0.13,6.),(8.,11.9,8.,0.12)] {
        w.colliders.insert(ColliderBuilder::cuboid(hx,hy).translation(vector![x,y]).restitution(0.55));
    }
    for x in 1..16 {
        w.colliders.insert(ColliderBuilder::cuboid(0.045_f32, 0.6_f32).translation(vector![x as f32,11.22]).restitution(0.35));
    }
    unsafe { WORLD=Some(w); }
}
#[no_mangle]
pub extern "C" fn drop_balls(x:f32,count:u32){
    if !x.is_finite(){return;}
    let world=unsafe { &mut *std::ptr::addr_of_mut!(WORLD) };
    let Some(w)=world else{return};
    let initial=w.balls.len();
    for i in 0..(count.min(32) as usize).min(MAX-initial) {
        let offset=((initial+i)*37%101) as f32 /100. - 0.5;
        let x=(x+offset*1.22).clamp(0.6,15.4);
        let y=0.8+i as f32*0.500;
        let handle=w.bodies.insert(RigidBodyBuilder::dynamic().translation(vector![x,-y])
          .linvel(vector![offset,0.]).ccd_enabled(true));
        w.colliders.insert_with_parent(ColliderBuilder::ball(0.152).restitution(0.6).friction(0.24),handle,&mut w.bodies);
        w.balls.push(handle);
    }
}
#[no_mangle]
pub extern "C" fn tick(wind:f32)->u32 {
    let world=unsafe { &mut *std::ptr::addr_of_mut!(WORLD) };
    let Some(w)=world else{return 0};
    let ax=if wind.is_finite(){wind.clamp(-4.,4.)}else{0.};
    w.physics.step(&vector![ax,11.0],&IntegrationParameters::default(),&mut w.islands,&mut w.broad,&mut w.narrow,
      &mut w.bodies,&mut w.colliders,&mut w.impulse,&mut w.multi,&mut w.ccd,None,&(),&());
    let ptr=std::ptr::addr_of_mut!(POSITIONS).cast::<f32>();
    for (i,h) in w.balls.iter().enumerate(){
        let xy=w.bodies[*h].translation();
        unsafe{ptr.add(i*2).write(xy.x);ptr.add(i*2+1).write(xy.y);}
    }
    w.balls.len() as u32
}
