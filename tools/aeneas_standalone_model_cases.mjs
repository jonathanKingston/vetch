export const names=['new_model'];
export const expected={fresh:3};
export function check(api,rows) {
  if (Object.keys(api).join()!=='new_model'||api.new_model.length!==0)
    throw Error('unexpected constructor surface');
  const value=JSON.parse(rows);
  const models=[api.new_model(),api.new_model()];
  models[0].tasks.push({id:1,title:'independent',done:true});
  models[0].next_id=2;
  models[0].filter=2;
  models.push(api.new_model());
  if(new Set(models).size!==3||new Set(models.map(m=>m.tasks)).size!==3)
    throw Error('model or collection was shared between calls');
  for(const model of [value,...models.slice(1)]) {
    if (Object.keys(model).sort().join()!=='filter,next_id,tasks'||model.filter!==0||
        model.next_id!==1||!Array.isArray(model.tasks)||model.tasks.length!==0)
      throw Error('unexpected initial model');
  }
  return {fresh:models.length};
}
