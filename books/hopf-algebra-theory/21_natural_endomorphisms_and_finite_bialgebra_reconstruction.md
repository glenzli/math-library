# 第二十一章　为什么看见所有模的张量积就能找回余乘

知道一门代数有哪些模，与知道怎样把两个模张量起来，是两层信息。以群表示为例，一个群元在张量积上同时作用于两边，而一般代数元素可能需要分成若干对作用后再相加。要说明这一规则可从张量结构恢复，我们先找一个不会漏掉任何作用的试验对象：左正则模。它的单位向量既足以制造通往任意模的映射，也能在两份正则模的张量积中区分全部候选余乘。于是结合律和单位律不再只是范畴图上的公理，而成为余结合与余单位的具体等式。

## 21.1　正则模的一个向量决定所有分量

设 $A$ 是域 $k$ 上有限维含幺结合代数。记 $\mathcal C$ 为其有限维左模的范畴，$U:\mathcal C\to\operatorname{Vect}^{\rm fd}_k$ 为遗忘函子，$\rho_V(a)$ 为元素 $a$ 在模 $V$ 上的作用。自然线性算子是向量空间线性映射族 $\eta_V:U(V)\to U(V)$，要求与每个 $A$-线性态射交换；不要求每个 $\eta_V$ 自己是 $A$-线性的。

**引理 21.1（正则模取值）。** 映射 $a\mapsto(\rho_V(a))_V$ 给出代数同构 $A\simeq\operatorname{End}(U)$。更一般地，对 $n\ge1$，函子
$$
U_n(V_1,\ldots,V_n)=U(V_1)\otimes\cdots\otimes U(V_n)
$$
定义在 $\mathcal C^n$ 上，其自然线性算子的代数同构于 $A^{\otimes n}$。

**证明。** 任意向量 $v\in V$ 都给出一个左模态射 $f_v:A\to V$，其中 $f_v(b)=bv$。如果 $a=\eta_A(1)$，由自然性便有 $\eta_V(v)=f_v(a)=av$。反过来，$a$ 的作用总与模态射交换，因此给出自然算子；复合次序与 $A$ 中相乘次序相同。对 $n$ 个模，把向量 $v_j$ 各自对应的 $f_{v_j}$ 张量起来；任意自然算子的全部分量都由
$$
\eta_{A,\ldots,A}(1\otimes\cdots\otimes1)\in A^{\otimes n}
$$
决定。反过来，任一张量中的纯张量逐槽作用，有限线性和给出自然算子；在正则模的单位张量处取值恢复这个张量。先检查纯张量的复合，再用双线性，即得代数同构。$\square$

## 21.2　余乘读自两个模，余单位读自单位模

给 $\mathcal C$ 一个幺半张量结构，记其张量积为 $\boxtimes$、单位为 $\mathbf1$。假定 $U$ 有强幺半结构，也就是有自然同构 $U(V)\otimes U(W)\simeq U(V\boxtimes W)$ 及 $k\simeq U(\mathbf1)$，并且与结合和单位同构相容。以下经它们识别相应的底层向量空间。

**定理 21.2（有给定模遗忘函子的有限双代数恢复）。** 上述数据唯一决定 $A$ 上一个双代数结构。它的 $\Delta:A\to A\otimes A$ 由张量模上的作用决定，它的 $\varepsilon:A\to k$ 由单位模上的作用决定。反过来，任一这样的双代数结构都给出所述张量结构。

**证明。** 对固定 $a\in A$，$a$ 在 $V\boxtimes W$ 上的作用经识别给出 $U_2$ 的自然算子。由引理 21.1，这是唯一张量 $\Delta(a)$ 逐槽作用的结果。单位模一维，$a$ 在其上以唯一标量 $\varepsilon(a)$ 作用。因为这些作用都保单位和乘法，引理的代数同构表明 $\Delta,\varepsilon$ 都是含幺代数同态。若 $\Delta(a)=\sum_t b_t\otimes c_t$，则
$$
a(v\otimes w)=\sum_t b_t v\otimes c_t w.
\tag{21.1}
$$
在 $(V\boxtimes W)\boxtimes Z$ 上使用此式两次，逐槽作用的张量是 $(\Delta\otimes\operatorname{id})\Delta(a)$；另一种括号给 $(\operatorname{id}\otimes\Delta)\Delta(a)$。结合同构是模同构，忘却后就是向量空间的标准结合，故这两张量给同一个自然算子；引理 21.1 的三槽单射给出余结合律。类似地，在 $\mathbf1\boxtimes V$ 与 $V\boxtimes\mathbf1$ 上读出 $(\varepsilon\otimes\operatorname{id})\Delta(a)=a=(\operatorname{id}\otimes\varepsilon)\Delta(a)$。

反向，由 $\Delta$ 按式 (21.1) 赋予普通向量空间张量积左模作用，由 $\varepsilon$ 定义一维单位模。$\Delta$ 和 $\varepsilon$ 保乘法、单位，确保作用成立；余结合和余单位公理确保普通结合与单位同构是模态射。幺半相容图在底层向量空间中交换，遗忘函子忠实，所以它们也在模范畴中交换。这样恢复的结构通过给定的底层同构与原结构一致。$\square$

有限维条件使左正则模属于所用的范畴；证明没有从一个任意范畴先建立模范畴实现，也没有声称忘掉 $U$ 后还能唯一恢复 $A$。一般有限张量范畴的恢复定理具有更完整的假设和结论，参见 [Etingof、Gelaki、Nikshych、Ostrik，Tensor Categories 讲义，第 1.21 节](https://math.mit.edu/~etingof/tenscat1.pdf#page=43)。

## 21.3　同一个代数的两种张量法

**例 21.3（特征二的对偶数）。** 设 $\operatorname{char}k=2$，令 $A=k[u]/(u^2)$。单位模都取 $\varepsilon(u)=0$，而余乘可选
$$
\Delta_0(u)=u\otimes1+1\otimes u,\qquad
\Delta_1(u)=u\otimes1+1\otimes u+u\otimes u .
$$
两式右边的平方都为零，故能定义含幺代数同态。对第一式，连续拆两次得到三个槽各带一个 $u$ 的三项和；对第二式，换生成元 $g=1+u$ 即得到 $\Delta_1(g)=g\otimes g$，连续拆两次都给 $g\otimes g\otimes g$。余单位代入同样成立。因此两种张量积都合法。若 $u$ 在 $V,W$ 上分别作用为 $N,M$，则 $\Delta_0$ 的张量作用为 $N\otimes I+I\otimes M$，$\Delta_1$ 再多一项 $N\otimes M$。下一章将用类群元判断这两份双代数不只是写法不同。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 取 $A=M_2(k)$，用标准左模说明 $a=E_{12}$ 确实给 $U$ 的自然算子，但分量不全是模态射。哪些 $a$ 的所有分量都是模态射？

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 特征二下令 $V$ 是例 21.3 中的二维模，取基 $v_1,v_2$，使 $uv_2=v_1,\ uv_1=0$。分别用 $\Delta_0,\Delta_1$ 计算 $u$ 在 $V\otimes V$ 上的四个基向量的像，并求秩。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 如果改成 $\operatorname{char}k\ne2$，证明 $k[u]/(u^2)$ 不存在双代数结构，不只是在上述两个公式中选不到。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 给定有限群 $G$。将 $k^G$ 的模按 $G$ 分次理解，规定张量积中 $V_g\otimes W_h$ 归入 $gh$ 次。用标签投影读出 $\Delta(\delta_b)$ 和 $\varepsilon(\delta_b)$，其中 $\delta_b$ 是 $b$ 处的点函数。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 取两元幺半群 $M=\{1,e\}$，其中 $e^2=e$、$e\ne1$。在 $k[M]$ 上令 $\Delta(m)=m\otimes m,\ \varepsilon(m)=1$。验证双代数公理，找一个自然算子在张量和单位上相容却不可逆的例子。

</div>
