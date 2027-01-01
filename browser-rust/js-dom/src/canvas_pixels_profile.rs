mod canvas_pixels_imports;

/// Origin-aligned RGBA8 image operations for the generated browser host.
pub mod canvas_pixels {
    use super::canvas_pixels_imports as host;
    pub use host::pixel_status as set_status;

    #[must_use = "call release_context when finished"]
    pub struct Context {
        raw: u32,
    }

    #[must_use = "call release_image when finished"]
    pub struct ImageData {
        raw: u32,
    }

    /// Request a readback-optimized local canvas by ID. Missing elements and unavailable contexts return None.
    pub fn context(id: &str) -> Option<Context> {
        let raw = host::pixel_context(id);
        if raw == 0 {
            None
        } else {
            Some(Context { raw })
        }
    }

    fn image(raw: u32) -> Option<ImageData> {
        if raw == 0 {
            None
        } else {
            Some(ImageData { raw })
        }
    }

    // Bound both allocation and signed Web IDL conversion. The image demos
    // scale each dimension to 720 or less before reading.
    fn valid_size(width: u32, height: u32) -> bool {
        width > 0 && height > 0 && width <= 4096 && height <= 4096
    }

    /// Allocate an empty image, limited to 1..=4096 on each axis.
    pub fn create_image_data(context: &Context, width: u32, height: u32) -> Option<ImageData> {
        if !valid_size(width, height) {
            return None;
        }
        image(host::pixel_create(context.raw, width, height))
    }

    /// Read from (0, 0) with the same size limit. A tainted canvas returns None.
    pub fn get_image_data(context: &Context, width: u32, height: u32) -> Option<ImageData> {
        if !valid_size(width, height) {
            return None;
        }
        image(host::pixel_get(context.raw, width, height))
    }

    pub fn put_image_data(context: &Context, image: &ImageData) -> bool {
        host::pixel_put(context.raw, image.raw)
    }

    pub fn byte_length(image: &ImageData) -> u32 {
        host::pixel_length(image.raw)
    }

    /// A valid channel is in 0..=255.
    pub fn channel(image: &ImageData, offset: u32) -> Option<u32> {
        if offset >= byte_length(image) {
            return None;
        }
        Some(host::pixel_read(image.raw, offset))
    }

    /// Write one whole pixel. The browser applies Uint8ClampedArray rounding.
    pub fn set_rgba(image: &ImageData, offset: u32, r: f64, g: f64, b: f64, a: f64) -> bool {
        if offset % 4 != 0 || offset >= byte_length(image) {
            return false;
        }
        host::pixel_write(image.raw, offset, r, g, b, a)
    }

    pub fn release_image(image: ImageData) {
        host::pixel_release(image.raw);
    }

    pub fn release_context(context: Context) {
        host::pixel_release(context.raw);
    }
}
