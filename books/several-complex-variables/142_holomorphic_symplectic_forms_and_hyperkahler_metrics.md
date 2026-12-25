# 第一百四十二章　全纯辛形式与超 Kähler 度量

Ricci 平坦 Kähler 流形允许非零平行全纯张量。特别重要的一种是全纯非退化二形式：它既有复几何中的型别约束，也有辛几何中的非退化条件。借助上一章的 Ricci 平坦存在性与 Bochner 平行性，可以将这样一个二形式转成实切丛上的四元数复结构。下面给出这个转换的点态线性代数与全局平行性论证。

## 142.1　全纯辛形式与典范丛

设 $(X,I)$ 为复维 $2m$ 的复流形。一个全纯辛形式 $\sigma$ 是全纯 $(2,0)$ 型二形式，满足 $d\sigma=0$，且在每个点作为复双线性交错形式非退化：即 $\iota_u\sigma=0$ 对 $u\in T^{1,0}X$ 蕴含 $u=0$。非退化交错形式只能出现在偶维：交错矩阵 $M$ 满足 $M^{\mathsf T}=-M$，若奇维则 $\det M=-\det M$，只能为零。偶维时，在任意复线性辛基下可将它写成 $\sigma=\sum_{j=1}^m e^j\wedge f^j$；基可通过选一对配对为 $1$ 的向量、分解其交错正交补并归纳得到。这既证明 $\sigma^m=m!e^1\wedge f^1\wedge\cdots\wedge e^m\wedge f^m$ 处处非零，也证明反向 $\sigma^m\ne0$ 蕴含 $\sigma$ 非退化（若某个非零向量在核中，收缩 $\sigma^m$ 也为零，和顶次形式非零矛盾）。

故具有全纯辛形式的复流形典范丛由 $\sigma^m$ 全纯平凡化。若 $X$ 紧 Kähler，则任何全纯二形式都自动闭：它是 Dolbeault 调和形式（$(2,0)$ 型使 $\bar\partial^*$ 的值为零），再由 Kähler 恒等式是 de Rham 调和形式，故 $d$-闭。因此在紧 Kähler 情形，给定全纯非退化二形式已经足够。

## 142.2　平行全纯辛形式产生另一个实线性算子

现在设 $X$ 紧连通 Kähler，$\sigma$ 为全纯辛形式。典范丛平凡蕴含 $c_1(X)=0$。使用第 141 章的 Calabi–Yau 存在性结论，选 Ricci 平坦 Kähler 度量，其实度量记为 $g$。由上一章 Bochner 论证，$\sigma$ 对 Levi-Civita 联络 $\nabla$ 为平行张量。

令 $\sigma=\alpha+i\beta$，其中 $\alpha,\beta$ 是实二形式。把复形式评价在实切向量上，其 $(2,0)$ 型意味着
$$
              \sigma(Iu,v)=i\sigma(u,v),\qquad \sigma(u,Iv)=i\sigma(u,v).
$$
因此 $\alpha(Iu,v)=\alpha(u,Iv)=-\beta(u,v)$。定义实线性算子 $A$：
$$
                               \alpha(u,v)=g(Au,v).
\tag{142.1}
$$
因 $\alpha$ 交错，$A^*=-A$。它也可逆：若 $Au=0$，则 $\alpha(u,v)=0$ 对全体实 $v$ 成立，代 $Iv$ 得 $\beta(u,v)=0$，故 $\sigma(u,v)=0$ 对全体实 $v$；由 $\sigma$ 的复非退化性，实向量 $u$ 的 $(1,0)$ 部分为零，而实向量还等于其 $(1,0)$ 部分及共轭之和，所以 $u=0$。利用原 $I$ 的酉性 $I^*=-I$，
$$
          g(AIu,v)=\alpha(Iu,v)=\alpha(u,Iv)=g(Au,Iv)
                         =-g(IAu,v),
$$
故 $AI=-IA$。最后 $\alpha$ 与 $g$ 都平行，求 $\nabla$ 导数得 $\nabla A=0$。

这里不能直接断言 $A^2=-I$：其不同方向可能有不同的奇异值，需要严格的归一化。这也是从全纯辛形式构造四元数结构时不可省略的一步。

## 142.3　归一化及超 Kähler 三元组

因为 $A$ 斜伴随且可逆，$-A^2$ 为严格正的对称算子：$g(-A^2u,u)=\|Au\|^2>0$。令 $P=(-A^2)^{1/2}$ 为标准正定平方根。它与 $A,I$ 均交换：二者与 $-A^2$ 交换，故保持其特征空间，而平方根在每一特征空间按对应特征值的正平方根作用。$P$ 平行，因为 $\nabla$ 的平行传输是等距映射，且与 $-A^2$ 相容，从而由正定平方根的唯一性与 $P$ 相容。平方根还依赖正定矩阵光滑，故确为光滑平行算子。

设新实度量
$$
                \widetilde g(u,v)=g(Pu,v),\qquad
                J=P^{-1}A,\qquad K=IJ .
\tag{142.2}
$$
则 $\widetilde g$ 对称严格正，且 $\nabla\widetilde g=0$；原联络 $\nabla$ 无挠，故仍是 $\widetilde g$ 的 Levi-Civita 联络。直接有
$$
                   I^2=J^2=K^2=-1,\qquad IJ=K=-JI.
\tag{142.3}
$$
例如 $J^2=P^{-2}A^2=-1$，$IJ=-JI$ 从 $I$ 与 $P$ 交换、与 $A$ 反交换得出；$K^2=IJIJ=-I^2J^2=-1$。三者都平行，并关于新度量正交。对 $J$，先注意它对原 $g$ 斜伴随且 $J^2=-1$，故为 $g$ 等距；因它和 $P$ 交换，故也保持 $\widetilde g$。$I$ 同理，$K$ 为它们的乘积，故亦如此。

对于无挠联络，任何平行近似复结构 $L$ 的 Nijenhuis 张量为零：把 Lie 括号换为 $[u,v]=\nabla_uv-\nabla_vu$，利用 $\nabla L=0$，所有项成对抵消。因此由 Newlander–Nirenberg 定理，$I,J,K$ 均可积。它们的实二形式
$$
             \omega_I(u,v)=\widetilde g(Iu,v),\quad
             \omega_J(u,v)=\widetilde g(Ju,v),\quad
             \omega_K(u,v)=\widetilde g(Ku,v)
$$
均平行；无挠联络下外微分是协变外微分的交错化，故这些形式闭。于是 $\widetilde g$ 同时关于三种复结构为 Kähler，并满足四元数关系。这种结构称为超 Kähler（hyperkähler）结构。

新形式还精确恢复原 $\sigma$。由 (142.1) 与 (142.2) 有 $\omega_J(u,v)=g(PJu,v)=g(Au,v)=\alpha(u,v)$。并且
$$
             \beta(u,v)=-\alpha(Iu,v)=-g(AIu,v)=g(IAu,v)=\omega_K(u,v).
$$
因此 $\sigma=\omega_J+i\omega_K$。这个构造允许修改初始 Ricci 平坦度量为 $\widetilde g$；并未声称任意指定 Kähler 类的 Ricci 平坦度量对任意归一化的 $\sigma$ 已自动满足 (142.3)。

## 142.4　反向关系及 holonomy

反过来，设实维 $4m$ 的 Riemann 流形具有平行、正交的 $I,J,K$ 满足 (142.3)。上面的无挠性论证同样给三者 Kähler。令 $\sigma_I=\omega_J+i\omega_K$，则
$$
                 \sigma_I(Iu,v)=-\omega_K(u,v)+i\omega_J(u,v)
                                                =i\sigma_I(u,v),
$$
其中用 $JI=-K,\ KI=J$。同理另一槽位也满足复线性，故相对于 $I$ 为 $(2,0)$ 型；其平行性使它闭且全纯。若实 $u$ 满足 $\sigma_I(u,v)=0$ 对全体实 $v$，则 $\omega_J(u,v)=0$，因 $J$ 可逆而 $u=0$，故复线性辛形式非退化。由上一节典范平凡化，$\sigma_I^m$ 全纯非零且平行，故典范联络曲率为零。Kähler 情形典范曲率等于负 Ricci 形式，从而超 Kähler 度量 Ricci 平坦。

Holonomy 群保持 $g,I,J,K$，因而包含于将实正交变换中与这三个算子交换的紧辛群 $Sp(m)$（等价地，在四元数向量空间上保持四元数 Hermitian 内积的群）。这只是包含关系；例如平坦超 Kähler 环面的 holonomy 更小，而并非必等于 $Sp(m)$。由此我们得到：紧全纯辛 Kähler 流形能够赋予超 Kähler 度量，其一种构造依赖 Calabi–Yau 存在性；反向超 Kähler 结构给每个基本复结构上的全纯辛形式。

## 习题

<div data-mb-exercise="ch142-ex01">

**练习 142.1。** 对 $\mathbb C^{2m}$ 上标准全纯二形式 $\sigma=\sum_{j=1}^m dz_{2j-1}\wedge dz_{2j}$，计算 $\sigma^m$，并验证其非退化性。

</div>

<div data-mb-exercise="ch142-ex02">

**练习 142.2。** 证明 (142.1) 中 $A^*=-A$、$AI=-IA$，并说明为何 $\alpha=\operatorname{Re}\sigma$ 自身在实向量空间上非退化。

</div>

<div data-mb-exercise="ch142-ex03">

**练习 142.3。** 假设一个实四元数 Hermitian 空间有标准正交复结构 $I,J_0,K_0$，令 $A=cJ_0$、$c>0$。计算 (142.2) 的 $P,\widetilde g,J,K$，说明归一化与原度量缩放的关系。

</div>

<div data-mb-exercise="ch142-ex04">

**练习 142.4。** 由 $I^2=J^2=-1,IJ=-JI$ 直接核对 $K^2=-1,JK=I,KI=J$。再证明三个算子两两反交换。

</div>

<div data-mb-exercise="ch142-ex05">

**练习 142.5。** 在已有超 Kähler 三元组上证明 $\sigma_I=\omega_J+i\omega_K$ 为 $(2,0)$ 型，且 $\sigma_I^m$ 平行非零。说明这如何推出 Ricci 平坦而无需再解 Monge–Ampère 方程。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十二章)
