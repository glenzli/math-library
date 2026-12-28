# #h-6f4b9f51107ba00b 左消去幺半群的准恒等式障碍

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/05_equational_classes_and_hsp.md 第81–85行练习5.1及 books/universal-algebra/SOLUTIONS.md 第339–345行完整题解；固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-1d2ed4de0de5edb8（练习5.1：左消去幺半群的 HSP 障碍）：真实单位和二元乘法签名中，满足幺半群公理且满足带前提断言 ab=ac→b=c 的类对子代数、任意集合指标积（含空积）封闭，但不对满同态像封闭；实际非负整数加法按正整数折成同一类的二元素 max 幺半群给出反例，因此此类不可能由任何一组普通恒等式定义。

证明：签名只有一个零元常量和一个二元符号，直接复用 @h-f21931bce4d5a951 的真实 FirstOrder.Language 及其原始解释 actualZero、actualJoin；名字源于上一个并半格例子，此处仅是符号重命名，并不假定任何并/幂等/交换公理。以 RawMonoidLaws 定义原始语言解释的结合律和左右单位律，LeftCancelLaws 再加真实左消去条件。对三个变量的真实 Language.Term ab 与 ac、b 与 c，用真实项求值引理严格证明该带前提断言的所有赋值形式恰等价于左消去条件。这个前提不是一个处处成立的恒等式。

对子代数，实际嵌入是单射真实语言同态；直接复用 @h-d5914ef6e855e4f1 的真实零元和二元运算的同态保留公式（其签名相同，公式对任意原始 Structure 成立）。把结合、单位律沿实际单射同态反射回来。若 b、c 在同一左乘后相等，映至母代数利用其左消去条件，再用嵌入单射得 b=c。对任意非限制有限的集合指标积，按 @h-9b3a799cb16f0ef8 的真实 coordinate_structure 明确证明实际零和二元运算逐坐标求值；各坐标结合及单位律、左消去性均成立，由函数外延给出整个积的结论，空指标同样成立（没有坐标需要验证）。复用 @h-6983920b598f5f10 的真实非空 AlgebraObject 及真实 Product，给出整个 LeftCancelClass 的 S/P 封闭。

取 ℕ 上实际加法解释和 0，Mathlib Nat.add_assoc、左右单位及 Nat.add_left_cancel 保证这是左消去幺半群。取 Bool 上实际 max 和 false，直接复用真实带底并半格结构及其幺半群律。定义正性指示 positiveFlag(n)=decide(n≠0)，显式证明其在0取false，在1取true，值true当且仅当n>0，且 positiveFlag(a+b)=max(positiveFlag(a),positiveFlag(b))。因此构造真实原始语言 Hom 正性指示，两个值都取得，故满射；证明它的实际核关系精确为 a=0↔b=0，即把正整数全部辨认到一起并保留零为另一类。目标实际 max(true,false)=max(true,true)，而 false≠true，所以真实幺半群目标不具有左消去性。明确证实原像中 1+0≠1+1，却在此满同态像中变为相等，而 0 与1的像仍不同。利用实际满同态保持普通恒等式的 HSP 定理正向，若这个类等于任何 ModelsClass E，则其 H 封闭，和具体反例矛盾。整个题目和题解所有结论真实匹配，没有把带前提断言误作无条件恒等式，也没有用已封闭的左消去结构作为目标的预设。
