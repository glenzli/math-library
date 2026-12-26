# 第三章　交换剩余有序幺半群与完备性

如果把原子的资源数量记成整数，张量就用加法来合并，而线性蕴涵可以用减法计算所缺的量。本章提取这一计算的顺序条件。给定资源 $a$ 与目标 $b$，蕴涵 $a\Rightarrow b$ 满足一个换边规则，它把「和 $a$ 合在一起足以达到 $b$」改写成对一个元素的比较。用这个条件可以验证每条相继式规则，也可以把公式按互推关系商掉，做成一个能检验所有相继式的模型。

## 3.1 乘法与它的剩余运算

**定义 3.1（交换剩余有序幺半群）。** 设 $(M,\le)$ 是偏序集，$(M,\cdot,e)$ 是交换幺半群。要求乘法在两个变量上分别单调。若有二元运算 $\Rightarrow$ 对所有 $x,a,b\in M$ 满足
$$
x\cdot a\le b\quad\Longleftrightarrow\quad x\le a\Rightarrow b,
\tag{3.1}
$$
称 $a\Rightarrow b$ 为乘法的剩余，称该结构为交换剩余有序幺半群。式 (3.1) 表明它是满足 $x\cdot a\le b$ 的最大元素，因而由偏序的反对称性知它唯一。单位 $e$ 可以在偏序中的不同位置，由具体模型决定。

取 $x=a\Rightarrow b$，由自反性与式 (3.1) 得
$$
(a\Rightarrow b)\cdot a\le b.
\tag{3.2}
$$
这条不等式在蕴涵左规则中用于把输入与条件合起来。取任一评价 $v\colon P\to M$，按下式解释公式和左背景
$$
\begin{aligned}
v(1)&=e,&
v(A\otimes B)&=v(A)\cdot v(B),&
v(A\multimap B)&=v(A)\Rightarrow v(B),\\
v(\Gamma)&=\prod_{A\text{ 在 }\Gamma\text{ 中出现}}v(A),&
v(\varnothing)&=e .
\end{aligned}
$$
这里每次出现都进入乘积，交换性与结合性保证乘积适合有限多重集。相继式 $\Gamma\vdash C$ 在评价 $v$ 下成立，意为 $v(\Gamma)\le v(C)$。

**例 3.2（整数的剩余）。** 取 $(M,\le,\cdot,e)=(\mathbb Z,\le,+,0)$，剩余为 $a\Rightarrow b=b-a$。加法的单调性与 $x+a\le b$ 当且仅当 $x\le b-a$ 验证了全部假设。例如 $v(p)=2$ 时，$p\vdash p\otimes p$ 的不等式是 $2\le4$。这一相继式在该评价下成立。取 $v(p)=-2$ 时，则变成 $-2\le-4$，给出同一相继式的反例。普遍成立需要遍历所有评价。

## 3.2 每条规则都保持成立

**定理 3.3（健全性）。** 由[第一章](01_multiplicative_sequents_and_resource_balance.md)的规则可导的相继式，在每个交换剩余有序幺半群的每个评价下都成立。

**证明。** 固定一个模型和评价，记各个大写公式与背景的取值为相应的小写字母。恒等由偏序自反性得到，$1R$ 用 $e\le e$，$1L$ 用 $g\cdot e=g$。$\otimes L$ 的前提与结论左侧取值都为 $g\cdot a\cdot b$。对 $\otimes R$，从 $g\le a$、$d\le b$ 由两项的单调性得到 $g\cdot d\le a\cdot b$。

对 $\multimap R$，前提为 $g\cdot a\le b$，式 (3.1) 给出结论 $g\le a\Rightarrow b$。对 $\multimap L$，前提为 $g\le a$、$d\cdot b\le c$，故由单调性与式 (3.2)，
$$
g\cdot d\cdot(a\Rightarrow b)
\le d\cdot a\cdot(a\Rightarrow b)
\le d\cdot b
\le c .
$$
对于切，从 $g\le a$ 和 $d\cdot a\le c$ 得 $d\cdot g\le d\cdot a\le c$。所有规则保持不等式，沿证明树归纳即可。$\square$

**例 3.4（给平衡相继式一个反模型）。** 在两元素链 $0<1$ 上，取乘法为最小值、单位为 $1$，并令 $a\Rightarrow b=1$ 当 $a\le b$，其他情形取 $a\Rightarrow b=b$。若 $a\le b$，式 (3.1) 两边对每个 $x$ 都成立。若 $a>b$，则 $a=1,b=0$，两边同为 $x\le0$，所以这是一个模型。令 $v(p)=0$、$v(q)=1$，则 $v((p\multimap q)\multimap q)=1$，而 $v(p)=0$。因此[第二章](02_cut_elimination_and_finite_proof_search.md)的平衡相继式 $(p\multimap q)\multimap q\vdash p$ 也有一个二元反模型。

## 3.3 公式商本身是一个模型

为构造完备性所需的模型，定义公式之间的预序 $A\preceq B$，意为 $A\vdash B$ 可导。恒等给出自反性，切给出传递性。令 $A\sim B$ 当且仅当 $A\preceq B$ 且 $B\preceq A$。取等价类集 $M_{\mathrm{syn}}$ 并定义
$$
[A]\le[B]\ \Longleftrightarrow\ A\preceq B .
\tag{3.3}
$$
传递性使这一条件与代表元无关。例如若 $A'\sim A$ 与 $B'\sim B$，则 $A'\preceq A\preceq B\preceq B'$。反对称性由商掉互推关系得到。

**命题 3.5。** 在 $M_{\mathrm{syn}}$ 上定义
$$
[A]\cdot[B]=[A\otimes B],\qquad e=[1],\qquad [A]\Rightarrow[B]=[A\multimap B],
$$
得到交换剩余有序幺半群。

**证明。** 若 $A\preceq A'$、$B\preceq B'$，先用 $\otimes R$ 得 $A,B\vdash A'\otimes B'$，再用 $\otimes L$ 得 $A\otimes B\vdash A'\otimes B'$。这同时保证乘法良定义且分别单调。若 $A'\preceq A$、$B\preceq B'$，把 $A'\vdash A$ 和 $B\vdash B'$ 代入 $\multimap L$，再以 $\multimap R$ 移走 $A'$，得
$$
A\multimap B\vdash A'\multimap B' .
$$
若变换的是等价类的代表元，可在两个方向应用这项推理，从而剩余候选也良定义。

$A,B\vdash B\otimes A$ 可由恒等和 $\otimes R$ 得到，再用 $\otimes L$，这给出 $A\otimes B\preceq B\otimes A$。交换 $A,B$ 就得反向，因此类上的乘法交换。为证结合，从 $A,B,C$ 分别用 $\otimes R$ 组合出 $(A\otimes B)\otimes C$ 和 $A\otimes(B\otimes C)$。用两次 $\otimes L$ 以另一种括号方式合并每个推导的左侧，就得到这两个公式互推。$1,A\vdash A$ 由 $1L$ 得到，接 $\otimes L$ 得 $1\otimes A\vdash A$。反之 $\varnothing\vdash1$ 与 $A\vdash A$ 可用 $\otimes R$ 得 $A\vdash1\otimes A$。因此 $[1]$ 是两侧单位。

最后证式 (3.1) 在这些类上成立。$X,A\vdash B$ 可用 $\otimes L$ 变成 $X\otimes A\vdash B$；反过来，将由恒等和 $\otimes R$ 得到的 $X,A\vdash X\otimes A$ 切入后一个相继式，即恢复 $X,A\vdash B$。同样，$X,A\vdash B$ 由 $\multimap R$ 得到 $X\vdash A\multimap B$；反过来，先由两条恒等规则和 $\multimap L$ 得 $A,A\multimap B\vdash B$，再把 $X\vdash A\multimap B$ 切入，得到 $X,A\vdash B$。因此
$$
X\otimes A\vdash B
\quad\Longleftrightarrow\quad
X,A\vdash B
\quad\Longleftrightarrow\quad
X\vdash A\multimap B
$$
在可导意义下成立。按定义 (3.3) 即为剩余定律。$\square$

**定理 3.6（完备性）。** 若 $\Gamma\vdash C$ 在所有交换剩余有序幺半群的所有评价下成立，则它有无切推导。

**证明。** 对非空有限多重集 $\Gamma$ 选任一列举，令 $T_\Gamma$ 为其中全部出现的公式取任意一组括号得到的张量。若只有一个公式，取该公式本身；若 $\Gamma=\varnothing$，令 $T_\Gamma=1$。在命题 3.5 的模型中用 $v(p)=[p]$ 评价，由定义及公式归纳得 $v(A)=[A]$。故 $v(\Gamma)=[T_\Gamma]$。普遍有效性在该模型特别给出 $[T_\Gamma]\le[C]$，即 $T_\Gamma\vdash C$ 可导。

另一方面，每个 $\Gamma\vdash T_\Gamma$ 都可由恒等和 $\otimes R$ 得到，空背景用 $1R$。把这条证明切入 $T_\Gamma\vdash C$，得 $\Gamma\vdash C$。这棵证明可以包含切，由[第二章的切消去定理](02_cut_elimination_and_finite_proof_search.md)得到无切证明。$\square$

## 习题

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 在例 3.2 的模型中令 $v(p)=2,v(q)=5$，求 $v(p\multimap q)$。检验 $p,p\multimap q\vdash q$ 与 $p\multimap q\vdash1$ 是否在该评价下成立。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 用定义 (1.4) 直接核对例 3.4 中相继式的权重平衡，再计算两元素模型的取值。指出为何这一个评价就足以推出该相继式不可导。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 在任一交换剩余有序幺半群中，若 $a'\le a$ 且 $b\le b'$，证明 $a\Rightarrow b\le a'\Rightarrow b'$。分别写出单调性和剩余等价在何处使用。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 只用有序幺半群模型里的运算与次序，证明 $A\multimap B,B\multimap C\vdash A\multimap C$ 在每个模型中成立。说明为什么由此得到一个无切证明的存在性。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 在任一模型内证明 $e\Rightarrow a=a$。用相继式规则分别证明 $1\multimap A\vdash A$ 与 $A\vdash1\multimap A$，且两个证明都无切。

</div>
