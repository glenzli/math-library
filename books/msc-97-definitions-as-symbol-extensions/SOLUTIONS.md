# 习题解答

## 新谓词与旧命题

<div data-mb-solution="definition-language-finite-arrow-names-answer" data-mb-for="definition-language-finite-arrow-names">

**1.1** 有出箭头的对象为 $1,2$，故 $P$ 的解释是 $\{1,2\}$；有入箭头的对象为 $2,3$，故 $Q$ 为 $\{2,3\}$。二者交集包含对象 $2$，所以存在句为真。二者并不相等，例如 $1$ 满足 $P$ 不满足 $Q$，故全称双向蕴涵为假。

</div>

<div data-mb-solution="definition-language-definition-vs-loop-axiom-answer" data-mb-for="definition-language-definition-vs-loop-axiom">

**1.2** 取 $D=\{0,1\}$、$R=\{(0,1)\}$，没有任何自环。仍可定义 $P$，其唯一解释是空集，定义本身对每个对象均成立。新增的 $\exists x P(x)$ 却在此扩张为假；将定义代入，恰等价于旧语言句子 $\exists x R(x,x)$。因而这个附加句确实可以排除旧模型，并非只是缩写。

</div>

<div data-mb-solution="definition-language-sequential-abbreviations-answer" data-mb-for="definition-language-sequential-abbreviations">

**1.3** 每个旧结构由第一个定义唯一扩张出 $P$，随后把扩张后的语言作为第二步的旧语言，再应用定理 1.1 得唯一的 $Q$ 扩张。两步都保留最初旧符号的解释。故若某旧句子有反模型，两步扩张后仍保留该反模型；若在所有旧模型中成立，在所有新模型中也成立。因此两个定义合在一起仍保守。从 $Q(x)\leftrightarrow\neg P(x)$ 代入第一条，得到纯旧语言表达 $Q(x)\leftrightarrow\neg\exists y R(x,y)$，即没有出箭头。

</div>

<div data-mb-solution="definition-language-circular-label-answer" data-mb-for="definition-language-circular-label">

**1.4** 对第一条，无论 $P$ 的解释是哪一个子集，逐对象的 $P(x)\leftrightarrow P(x)$ 总为真。因此有 $2^n$ 个扩张。对第二条，任选一个对象，若 $P(x)$ 真则 $\neg P(x)$ 假，反之亦然，无法使双向蕴涵成立。对象集非空，故无扩张。两条式子的右侧都用到了正在加入的 $P$，而非旧语言公式；第一条不能唯一规定其意义，第二条则根本无法实现。

</div>

<div data-mb-solution="definition-language-unlisted-free-parameter-answer" data-mb-for="definition-language-unlisted-free-parameter">

**1.5** 令 $x=0,y=0$ 得 $P(0)$ 必真，再令 $x=0,y=1$ 得 $P(0)$ 必假，矛盾。一种修复是明确指定旧语言的对象常量 $c$（例如已规定解释为零），定义 $\forall x(P(x)\leftrightarrow x=c)$，这样一元谓词的意义只由 $x$ 决定。另一种是引入二元谓词 $P$，定义 $\forall x\forall y(P(x,y)\leftrightarrow x=y)$，保留两个参数。因为这里定义右侧分别只有列出的自由变元，两种都符合定理 1.1。

</div>

## 函数定义与选择

<div data-mb-solution="definition-function-empty-fiber-table-answer" data-mb-for="definition-function-empty-fiber-table">

**2.1** 输入二有两个许可输出，输入三没有许可输出，两处都违反定理 2.1 的恰好一个条件，所以 $D_h$ 无解。弱选择 $W_h$ 允许在输入二任选一个，但输入三仍无任何许可输出。由命题 2.3，它也无解。

</div>

<div data-mb-solution="definition-function-square-root-domain-answer" data-mb-for="definition-function-square-root-domain">

**2.2** 对 $x=-1$，没有实数 $y$ 满足 $y^2=x$；对 $x=1$，有 $y=\pm1$ 两个不同输出，故全实数对象集上的精确图定义无效。改取 $D=\mathbb R_{\ge0}$，对每个 $x\ge0$，连续函数 $y\mapsto y^2$ 在该半直线上从零递增并无上界，由介值性质有解；若 $0\le y<z$，则 $z^2-y^2=(z-y)(z+y)>0$，故解唯一。于是 $\forall x\forall y(h(x)=y\leftrightarrow y^2=x)$ 在这个对象集上确实唯一规定全函数，其值恰为非负平方根。

</div>

<div data-mb-solution="definition-function-inverse-criterion-answer" data-mb-for="definition-function-inverse-criterion">

**2.3** 许可输出集合为 $g^{-1}(\{x\})$。每个这样的集合非空，恰等价于 $g$ 满射；每个集合至多含一个元素，恰等价于 $g$ 单射。两者合在一起正是每个集合恰有一个元素，由定理 2.1 与定义可实现等价。在所给三对象函数中，$x=2$ 有许可输出 $\{1,2\}$，而 $x=3$ 的许可集合为空。因此两种障碍均发生，不能写成全域上唯一的反函数。

</div>

<div data-mb-solution="definition-function-selection-multiplicity-answer" data-mb-for="definition-function-selection-multiplicity">

**2.4** 根据命题 2.3，弱选择扩张数为 $1\cdot2\cdot2=4$。若加 $h(2)=h(3)$，共同输出必须在 $\{1,3\}\cap\{2,3\}=\{3\}$ 中；故唯一的填法是 $h(1)=2,h(2)=h(3)=3$。但原关系仍有两个输入拥有多个许可输出，违反定理 2.1，所以精确图定义 $D_h$ 不能实现。选了唯一一种填法不等于让原关系等同于该函数的图。

</div>

<div data-mb-solution="definition-function-nonconservative-graph-answer" data-mb-for="definition-function-nonconservative-graph">

**2.5** 新理论必语义推出旧句子 $\forall x\exists! y\,R(x,y)$，这是定理 2.1 的必要条件。取 $D=\{0\}$ 并令 $R=\varnothing$，原理论没有关系限制，故它是原模型；但输入零没有任何 $R$ 输出，故该旧句在此为假。由此证明新要求确实带来旧语言中的新增后承。只有当总有唯一输出已经由旧理论保证时，这样写新函数才只是给原有关系起名。

</div>
