# 第二十三章　洗牌与积分中的左右乘法，怎样产生 pre-Lie 结构

上一章的 dendriform 代数由两种树运算构造。这里改用两种看似毫不相干的数学对象：保持各自顺序的单词洗牌，以及有积分算子的普通多项式代数。前者根据第一个字母来自哪个单词拆分所有交错排列，后者借助乘积积分恒等式拆分普通的结合乘法。两种拆分都满足同样的三条关系，而这三条关系还能自动诱导前几章的左 pre-Lie 乘法。由此可以清楚区分“分裂结合运算”和“只满足 pre-Lie 关系”，而不将两类自由树强行等同。

## 23.1 单词洗牌的首字母分类

设 $S$ 为字母集，取以所有非空有限词为基的向量空间。对长度分别为 $m,n$ 的两词 $u,v$，$u*v$ 为所有保持 $u$ 内部顺序和 $v$ 内部顺序的交错词之和。整个过程中每个字母的来源位置都先保留身份；如果最后忘掉来源后两个结果是同一词，仍累计重数。例如单字母 $a$ 与自身洗牌给 $2aa$ 而不是 $aa$。

把这些交错方式分成两类：首字母来自 $u$ 的项之和记为 $u\prec v$，首字母来自 $v$ 的项之和记为 $u\succ v$。二者之和恰是 $u*v$。对首字母拆分 $u=au'$、$v=bv'$，可写递推
$$
u\prec v=a(u'*v),\qquad
u\succ v=b(u*v'),
\tag{23.1}
$$
这里右侧最前面的 $a,b$ 表示添加单字母，不是再作洗牌。空词是总洗牌乘法的单位，单侧操作采用（22.2）；两空词不需要定义两半操作。

**定理 23.1（洗牌的 dendriform 结构）。** 上述首字母拆分满足（22.1）的全部恒等式，$*$ 为交换的结合乘法，且 $u\succ v=v\prec u$。

**证明。** 对三个非空词 $u,v,w$，先给所有字母标上各自来源及词内编号。三词交错方式是保持三份词内顺序的总次序。看一个已给出的三词交错：若其首字母来自 $u$，从其中删去 $w$ 的字母，得到的 $u,v$ 两词交错首字母也来自 $u$；然后把该交错与 $w$ 再交错时，首字母仍来自前者。因此三词交错恰唯一对应 $(u\prec v)\prec w$ 的一项。同样可先删去 $u$，得到任意 $v,w$ 交错；和 $u$ 重组时首字母来自 $u$，故也唯一对应 $u\prec(v*w)$ 的一项。这证明第一条。

若首字母来自 $v$，先合 $u,v$ 时首字母必须来自 $v$，再与 $w$ 合时首字母仍来自该组合，给 $(u\succ v)\prec w$；另一顺序先合 $v,w$ 且首字母来自 $v$，再与 $u$ 合且首字母来自右边组合，给 $u\succ(v\prec w)$。两者的选择与最终总次序一一对应，证明第二条。

若首字母来自 $w$，先合 $u,v$ 时没有首字母限制，再与 $w$ 合时要求首字母来自 $w$，给 $(u*v)\succ w$；另一顺序先合 $v,w$ 且首字母来自 $w$，再与 $u$ 合而首字母来自右边组合，给 $u\succ(v\succ w)$。证明第三条。以上配对均保来源编号，故忘掉编号后连重数也正确。交换两个来源给出总洗牌的交换性及 $u\succ v=v\prec u$，结合性也由命题 22.1 得证。

例如对两个字母词 $ab$ 与单字母 $c$，有
$$
ab\prec c=abc+acb,\qquad ab\succ c=cab.
$$
虽然 $*$ 是交换的，单个半乘法一般并不交换。这种满足 $u\succ v=v\prec u$ 的特殊 dendriform 结构可只记一个 $\prec$；第一条关系成为 $(u\prec v)\prec w=u\prec(v\prec w+w\prec v)$。它常称为 Zinbiel 关系的一种左右约定。它比一般的三条 dendriform 关系附加了交换总乘法的特殊结构。

## 23.2 积分恒等式中的 Rota–Baxter 分裂

设 $A$ 为结合代数（不要求交换），$R:A\to A$ 为线性映射。若对任意 $a,b\in A$ 有
$$
R(a)R(b)=R(R(a)b+aR(b)),
\tag{23.2}
$$
称 $R$ 为权重零的 Rota–Baxter 算子。式中右边的 $R$ 作用于整个和，不能分裂成 $R(a)R(b)$ 的任意一项。定义
$$
a\prec b=aR(b),\qquad
a\succ b=R(a)b,\qquad
a*b=aR(b)+R(a)b.
\tag{23.3}
$$

**定理 23.2（Rota–Baxter 产生 dendriform 乘法）。** 在上述假设下，两个乘法（23.3）满足（22.1）；并且 $R(a*b)=R(a)R(b)$。

**证明。** 直接保持原结合乘法中各因子的顺序。第一条有
$$
(a\prec b)\prec c=aR(b)R(c)
=aR(bR(c)+R(b)c)=a\prec(b*c).
$$
中间等号由（23.2）得。第二条则为
$$
(a\succ b)\prec c=(R(a)b)R(c)=R(a)(bR(c))
=a\succ(b\prec c).
$$
这里仅需原乘法结合性。第三条为
$$
(a*b)\succ c=R(aR(b)+R(a)b)c
=R(a)R(b)c=a\succ(b\succ c).
$$
故三个恒等式成立。最后的 $R(a*b)=R(a)R(b)$ 正是（23.2），所以 $R$ 将导出的结合乘法映入原结合乘法。没有主张它必须是单射或者满射。

### 一个非交换积分例子

设底域为 $\mathbb R$，取 $A$ 为任意有限维结合实代数（例如实矩阵代数），考虑系数在 $A$ 的多项式代数 $A[t]$，$t$ 与系数交换。定义
$$
R(f)(t)=\int_0^t f(u)\,du
$$
按多项式系数逐项积分。此处 $f(u)g(v)$ 的系数顺序仍保留。

**引理 23.3（积分是权重零算子）。** 上述积分满足（23.2）。

**证明。** 积分的导数等于被积多项式，故
$$
\frac{d}{dt}(R(f)(t)R(g)(t))
=f(t)R(g)(t)+R(f)(t)g(t).
$$
乘积法则按原顺序成立，不需要交换系数。另一方面 $R(fR(g)+R(f)g)$ 的导数就是同一个右端。两个多项式在 $t=0$ 都为零；实系数多项式的导数与初值唯一确定自身，因此等式成立。由定理 23.2，积分给出两半乘法。

例如对常数矩阵 $B,C$，$R(B)=tB,R(C)=tC$，于是
$$
B\prec C=tBC,\qquad B\succ C=tBC,\qquad B*C=2tBC.
$$
这里尽管两个常数间的两半操作相同，若交换 $B,C$，原矩阵积通常不同。对一般不同次数的多项式，两半操作甚至不会相同。若 $A=\mathbb R$ 且 $f=t^p,g=t^q$，则
$$
f\prec g=\frac{t^{p+q+1}}{q+1},\qquad
f\succ g=\frac{t^{p+q+1}}{p+1}.
\tag{23.4}
$$
只有 $p=q$ 才必相同。

## 23.3 从两半乘法得到左 pre-Lie 恒等式

第二十章采用左 pre-Lie 约定：结合差 $(x\triangleright y)\triangleright z-x\triangleright(y\triangleright z)$ 在 $x,y$ 对换时不变。对于任意 dendriform 代数，定义
$$
x\triangleright y=x\succ y-y\prec x .
\tag{23.5}
$$
注意第二项反转了输入顺序，这与普通差 $x\succ y-x\prec y$ 不同。

**定理 23.4（诱导的左 pre-Lie 结构）。** 公式（23.5）满足左 pre-Lie 恒等式，而且它的反对称交换子是总结合乘法的交换子：
$$
x\triangleright y-y\triangleright x=x*y-y*x .
\tag{23.6}
$$

**证明。** 先直接展开（23.5）的交换子，得（23.6）。为证明结合差的对称性，用第二十章（20.2）的等价形式：定义 $L_x z=x\triangleright z$，只需证明 $[L_x,L_y]=L_{x\triangleright y-y\triangleright x}$。

展开两次操作的差，得到
$$
\begin{aligned}
[L_x,L_y]z={}&x\succ(y\succ z)-y\succ(x\succ z)\\
&-x\succ(z\prec y)+y\succ(z\prec x)\\
&-(y\succ z)\prec x+(x\succ z)\prec y\\
&+(z\prec y)\prec x-(z\prec x)\prec y.
\end{aligned}
$$
由（22.1）第二条，$x\succ(z\prec y)=(x\succ z)\prec y$，对换 $x,y$ 也成立，所以中间两行完全相消。第一行由（22.1）第三条等于 $(x*y-y*x)\succ z$。最后一行由（22.1）第一条等于 $z\prec(y*x-x*y)$。把剩下两项合并为
$$
(x*y-y*x)\succ z-z\prec(x*y-y*x)
=L_{x\triangleright y-y\triangleright x}z .
$$
这就证明了所需左乘算子恒等式，进而证明左 pre-Lie 恒等式。

对洗牌这个特殊实例，由 $x\succ y=y\prec x$ 知（23.5）恒为零。在自由二叉树代数中则不同，例如 $Y\triangleright Y=L-R$，不是零向量。两种具体模型都满足 dendriform 关系，但所诱导的 pre-Lie 运算并不一样。对 Rota–Baxter 分裂，（23.5）成为
$$
x\triangleright y=R(x)y-yR(x).
\tag{23.7}
$$
若原结合代数交换，这也恒为零；若取矩阵多项式积分，则常数矩阵 $B,C$ 满足 $B\triangleright C=t(BC-CB)$，可以非零。这体现了非交换次序对该诱导结构的作用。

## 23.4 普通结合性、dendriform 与 pre-Lie 的区别

定理 22.2 给出自由 dendriform 代数；定理 23.4 使每个这样的代数自动成为某个左 pre-Lie 代数。这里的“自动”并不表示该底层 pre-Lie 代数在同一个生成集合上也必须自由。要比较 operad 的自由对象，需要证明相应运算的全体关系，不能只看一个模型的低阶维数。

例如第二十二章计算的二次树空间维数为二，而第二十章一个生成颜色的自由左 pre-Lie 代数在二次中只有一个非平面根树。由 $Y\triangleright Y=L-R$ 可见仅使用该生成元的 pre-Lie 乘法在二次最多产生一个方向，而完整的 dendriform 代数还保留其他方向。即使两者之间可以通过忘去运算联系，底层代数并不是同一个自由对象。

进一步的关系可阅读 Marcelo Aguiar 的 [Prepoisson algebras](https://pi.math.cornell.edu/~maguiar/poisson.pdf)。本章的洗牌、积分及左 pre-Lie 结论已直接从双线性恒等式证明；没有引入其他变形或未验证的 operad 同构。

## 习题

<div data-mb-exercise="ch23-ex01">

分别计算 $ab*ac$、$ab\prec ac$ 和 $ab\succ ac$。这里同名 $a$ 允许来自两词的不同位置，必须保留重数。

</div>

<div data-mb-exercise="ch23-ex02">

对积分算子，取 $f=1,g=t,h=t^2$，分别直接算 $(f\prec g)\prec h$ 与 $f\prec(g*h)$，核对第一条 dendriform 关系而不直接引用定理。

</div>

<div data-mb-exercise="ch23-ex03">

设 $R$ 为权重零 Rota–Baxter 算子。用（23.3）证明若 $A$ 交换，则 $a\succ b=b\prec a$，并证明由（23.5）得到的 pre-Lie 运算恒为零。总乘法 $*$ 是否仍能非零？给一个积分实例。

</div>

<div data-mb-exercise="ch23-ex04">

取 $2\times2$ 实矩阵多项式及积分算子。以矩阵单位 $B=E_{12},C=E_{21}$ 为常数多项式，计算 $B\triangleright C$、$C\triangleright B$、$B*C-C*B$；直接核对（23.6）。

</div>

<div data-mb-exercise="ch23-ex05">

在第二十二章的自由二叉树代数中，用 $Y,L,R,P,Q,B,C,D$ 记号分别计算 $(Y\triangleright Y)\triangleright Y$ 和 $Y\triangleright(Y\triangleright Y)$。二者是否相等？说明为什么结果不违反左 pre-Lie 关系。

</div>
