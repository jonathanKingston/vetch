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
        view: u32,
        len: u32,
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

    fn image(raw: u32, width: u32, height: u32) -> Option<ImageData> {
        if raw == 0 {
            return None;
        }
        // Both callers checked the dimensions before allocation. One view per
        // image, bounded to the owned byte range and never exposed to the app.
        let len = width * height * 4;
        if host::pixel_length(raw) != len {
            host::pixel_release(raw);
            return None;
        }
        let view = host::pixel_view(raw);
        if view == 0 {
            host::pixel_release(raw);
            return None;
        }
        Some(ImageData { raw, view, len })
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
        image(
            host::pixel_create(context.raw, width, height),
            width,
            height,
        )
    }

    /// Read from (0, 0) with the same size limit. A tainted canvas returns None.
    pub fn get_image_data(context: &Context, width: u32, height: u32) -> Option<ImageData> {
        if !valid_size(width, height) {
            return None;
        }
        image(host::pixel_get(context.raw, width, height), width, height)
    }

    pub fn put_image_data(context: &Context, image: &ImageData) -> bool {
        host::pixel_put(context.raw, image.raw)
    }

    pub fn byte_length(image: &ImageData) -> u32 {
        image.len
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

    /// One RGBA8 pixel, red in the high byte and alpha in the low byte.
    pub fn rgba_word(image: &ImageData, offset: u32) -> Option<u32> {
        if offset % 4 != 0 || offset >= image.len {
            return None;
        }
        Some(host::pixel_word(image.view, offset))
    }

    /// Store an already quantized RGBA8 pixel, independent of machine byte order.
    pub fn set_rgba_word(image: &ImageData, offset: u32, color: u32) -> bool {
        if offset % 4 != 0 || offset >= image.len {
            return false;
        }
        host::pixel_set_word(image.view, offset, color)
    }

    /// Replace a complete RGBA8 frame without retaining the borrowed bytes.
    pub fn copy_rgba(image: &ImageData, bytes: &[u8]) -> bool {
        if bytes.len() != byte_length(image) as usize {
            return false;
        }
        host::pixel_copy(image.raw, bytes)
    }

    /// Resize the backing canvas. This clears its pixels.
    pub fn resize(context: &Context, width: u32, height: u32) -> bool {
        if !valid_size(width, height) {
            return false;
        }
        host::pixel_width(context.raw, width);
        host::pixel_height(context.raw, height);
        true
    }

    pub fn release_image(image: ImageData) {
        host::pixel_release(image.view);
        host::pixel_release(image.raw);
    }

    pub fn release_context(context: Context) {
        host::pixel_release(context.raw);
    }
}
