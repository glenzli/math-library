import { withEnglishView } from "../common/localized-entry.js";
import { mountLesson } from "../common/lesson.js";
import { spec } from "./lesson.js";
function mount(context) {
  if (context.language?.toLowerCase().split("-")[0] === "en") {
    return mountLesson(context, {
      ...spec,
      evaluate: (state) => spec.evaluate(state, { showField: false }),
    });
  }
  return mountLesson(context, spec);
}

export { mountLocalized as mount };
const mountLocalized = withEnglishView(mount);
