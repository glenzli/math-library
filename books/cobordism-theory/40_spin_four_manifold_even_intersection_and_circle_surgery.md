# 第四十章　四维自旋流形上的曲面自交为什么是偶数，基本群又怎样通过配边消去

在自旋曲面上，一条圈能否用带有相容自旋结构的盘封上，取决于圈所继承的自旋结构。从二维走到四维，圈的法标架拥有新的自由度：改变它绕圈的方式可以改变继承的自旋类型。另一方面，四维中的二维曲面会相互相交，一个曲面的自交整数正好通过切丛的第二 Stiefel–Whitney 类读出奇偶。本章把这两个事实接到一起，证明每一个闭连通光滑自旋四维流形都与一个单连通自旋四维流形配边，同时其整数交格保持偶性和签名不变量。

## 40.1 从整数自交到模二障碍

设 $M$ 为闭连通光滑定向四维流形。记 $L_M=H^2(M;\mathbb Z)/\mathrm{torsion}$，整数交形式是

$$
Q_M(a,b)=\langle a\smile b,[M]\rangle .
\tag{40.1}
$$

这里任选自由商中的整数类代表，因为任何扭结类的杯积都是扭结类，而 $H^4(M;\mathbb Z)\simeq\mathbb Z$ 无扭结。Poincaré 对偶与整数万有系数定理说明 $L_M$ 上这一对称整数形式是幺模的：帽积将自由商同构到 $H_2(M;\mathbb Z)/\mathrm{torsion}$，评价映射将另一份自由商同构到该自由群的整数对偶。交形式即由这两个同构给出。其对角化后的正负指数差即[第十章的签名](10_signature_and_middle_intersection_forms.md)。

对任意整数类 $a\in H^2(M;\mathbb Z)$，取第一陈类为 $a$ 的复线丛 $L$（复线丛由 $H^2$ 分类）。一个与零截面横截的光滑截面，其零集 $\Sigma$ 为闭定向二维子流形，允许不连通或为空，代表 $a$ 的 Poincaré 对偶。法丛 $N_\Sigma$ 由截面导数与 $L|_\Sigma$ 同构，因此

$$
Q_M(a,a)=\langle e(N_\Sigma),[\Sigma]\rangle .
$$

使用定向丛的 Whitney 公式 $TM|_\Sigma\simeq T\Sigma\oplus N_\Sigma$，得 $w_2(TM)|_\Sigma=w_2(T\Sigma)+w_2(N_\Sigma)$；交叉的一阶项因两丛都定向而为零。对每个连通闭定向曲面，$\langle w_2(T\Sigma),[\Sigma]_2\rangle=\chi(\Sigma)\bmod2=0$，而定向实二平面丛的 $w_2$ 是 Euler 类的模二约化。故

$$
\boxed{
Q_M(a,a)\equiv
\langle w_2(TM)\smile\bar a,[M]_2\rangle\pmod2,
}
\tag{40.2}
$$

其中横线表示模二约化，下标二表示模二基本类。这个证明不需要把所有模二曲面都实现成定向曲面，只使用能提升为整数类的那些数据。

## 40.2 偶交格的必要条件与反向限制

定向实切丛具有自旋结构的障碍是 $w_2(TM)$；该类为零时，自旋结构的等价类组成 $H^1(M;\mathbb Z/2)$ 的挠子。因此自旋四维流形的交格一定是偶的，即每个整数类 $a$ 都有偶数自交。

反向条件须检查模二数据是否都能从整数提升。模二系数的短正合列给

$$
H^2(M;\mathbb Z)\longrightarrow H^2(M;\mathbb Z/2)
\xrightarrow{\ \beta\ } H^3(M;\mathbb Z)
\xrightarrow{\times2}H^3(M;\mathbb Z).
\tag{40.3}
$$

若 $H^3(M;\mathbb Z)$ 无非零二阶元（由 Poincaré 对偶，等价于 $H_1(M;\mathbb Z)$ 无非零二阶元），则模二约化满射。若交格偶，则 (40.2) 说明 $w_2(TM)$ 与 $H^2(M;\mathbb Z/2)$ 的每一个类的杯积评价均为零；模二 Poincaré 对偶的非退化性强制 $w_2(TM)=0$。特别地，单连通时有

$$
\boxed{M\text{ 自旋}\quad\Longleftrightarrow\quad Q_M\text{ 偶}.}
\tag{40.4}
$$

且自旋结构等价类唯一，因为 $H^1(M;\mathbb Z/2)=0$。

举例来说，$\mathbb{CP}^2$ 的 $H^2$ 由超平面类 $h$ 生成且 $\langle h^2,[M]\rangle=1$，交格为 $(1)$，因而不自旋。反方向定向只把形式乘以负一，仍为奇。$S^2\times S^2$ 的两因子生成类满足 $a^2=b^2=0$、$\langle ab,[M]\rangle=1$，故

$$
Q_{S^2\times S^2}=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

其自交 $2mn$ 恒偶，签名为零，且单连通所以自旋。这些计算区分的是流形整格的性质，而非只看签名：$\mathbb{CP}^2\#\overline{\mathbb{CP}^2}$ 也有签名零，但其交格为 $\mathrm{diag}(1,-1)$，故仍不自旋。这里使用连通和的自由交格为两块直和，由去盘后 Mayer–Vietoris 及可取支撑于各块内部的上同调代表可得。

## 40.3 圈的两种法标架中，必有一种允许自旋手术

设 $\gamma:S^1\hookrightarrow M$ 为定向光滑嵌入圈，$M$ 已有自旋结构。给 $\gamma$ 的切向选正方向后，其秩三实法丛自然定向。定向秩三丛在圈上平凡（结构群 $SO(3)$ 连通；沿弧平凡化后端点的粘接矩阵可沿群内路径消去）。故可选一个有向法标架，得到管状邻域 $S^1\times D^3$。法标架的同伦类有两种：两份标架之差为圈上的 $SO(3)$ 值映射，而 $\pi_1(SO(3))\simeq\mathbb Z/2$。

沿 $\gamma$ 将单位切向与法标架合成四维正交标架。自旋双覆盖限制到该标架族后，得到一份圈自旋结构。若改变法标架，使变化在 $SO(3)$ 中绕一次非平凡圈，则它嵌入 $SO(4)$ 后在 $\operatorname{Spin}(4)$ 的提升从一个点走到它的负点。原因是固定切向轴的 $\operatorname{Spin}(3)\subset\operatorname{Spin}(4)$ 覆盖固定轴的 $SO(3)$，其非平凡圈的提升恰有异号端点。因此两种法标架令自旋双覆盖的单值性互相切换。一种得到可填盘的自旋圈，另一种不可填盘（见[第二十九章](29_arf_invariant_spin_surgery_and_surface_bordism.md)）。

使用可填盘的那份法标架，在 $M\times[0,1]$ 的上端沿 $S^1\times D^3$ 附加五维二柄 $D^2\times D^3$。把角光滑化后得到紧定向五维流形 $W$，下边界为 $-M$，上边界是

$$
M_\gamma=(M\setminus\operatorname{int}(S^1\times D^3))
\cup_{S^1\times S^2}(D^2\times S^2).
\tag{40.5}
$$

这里 $D^k$ 指闭 $k$ 维盘。二柄可缩，有唯一自旋结构（同伦类型为点）；它在附着区 $S^1\times D^3$ 上诱导的恰是沿圈可填盘的自旋结构，其余三条标架由盘方向给出。附着区的自旋结构差由 $H^1(S^1\times D^3;\mathbb Z/2)\simeq\mathbb Z/2$ 检测，因此所选标架使两份结构在附着区同构，可以粘接。于是 $W$ 是自旋配边，且 $M_\gamma$ 获得与之相容的边界自旋结构。注意并非任取标架都能使自旋结构延伸。

## 40.4 反复切掉生成圈，得到单连通代表

令 $A=M\setminus\operatorname{int}(S^1\times D^3)$。包含 $M\setminus\gamma\hookrightarrow M$ 在基本群上给同构：任何圈可通过一般位置避开 $\gamma$，同伦的二维参数域也可通过相对端点的横截扰动避开 $\gamma$，因为 $1+1<4$、$2+1<4$。而 $M\setminus\gamma$ 沿每一纤维的径向向外收缩到 $A$，所以 $\pi_1(A)\simeq\pi_1(M)$。这也说明 $A$ 连通。式 (40.5) 中 $D^2\times S^2$ 单连通，交界 $S^1\times S^2$ 的基本群由平行于原圈的圈生成，故 van Kampen 给

$$
\boxed{\pi_1(M_\gamma)
=\pi_1(M)/\langle\!\langle[\gamma]\rangle\!\rangle .}
\tag{40.6}
$$

双角括号表示正规闭包，基点路径的选取只改变共轭代表。由于紧光滑流形有有限 CW 型，$\pi_1(M)$ 有有限生成元。每个生成元可表示为光滑嵌入圈，使用四维的一般位置将代表圈彼此分离（两个一维参数的维数和小于四；允许先用路径把基点移开至不同位置，留下共轭类）。选择各圈可填盘的法标架，在这些互不相交的邻域进行二柄手术，最终杀掉全部生成元，得到单连通的自旋代表 $M'$。逐次粘接自旋配边说明 $[M']=[M]$ 于 $\Omega_4^{\operatorname{Spin}}$。

手术还给出 Euler 特征数的变化。被拿走的 $S^1\times D^3$ 特征数零，换入的 $D^2\times S^2$ 特征数二，共同边界 $S^1\times S^2$ 的特征数零。故每次 $\chi(M_\gamma)=\chi(M)+2$。由定向配边签名不变性，第十章给 $\sigma(M_\gamma)=\sigma(M)$。设一共进行了 $k$ 次手术，最终单连通。对闭连通定向四维流形，Poincaré 对偶给 $\chi(M)=2-2b_1(M)+b_2(M)$，其中 Betti 数取有理系数。故

$$
b_2(M')=b_2(M)+2(k-b_1(M)),\qquad
\sigma(M')=\sigma(M).
\tag{40.7}
$$

这里 $k$ 至少为 $b_1(M)$，因为每个生成元至多给 Abel 化提供一个自由生成元。手术并非保持全部同调，更不是保持微分同胚类型；它只是为配边等价提供一个更便于研究的单连通代表。下一章将从自旋几何进一步限制这一代表乃至原流形的签名。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 设 $M=S^2\times S^2$。计算 $a=3u-2v$ 的自交以及与 $b=-u+4v$ 的互交（$u,v$ 为两个因子生成类）；核对交格的行列式与签名。

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 设 $M$ 为闭连通光滑定向四维流形，$H_1(M;\mathbb Z)$ 是有限奇数阶群。若交格偶，严格证明 $M$ 自旋。若这一阶数改成偶数，指出论证中不再自动成立的部分。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 令 $N=\mathbb{CP}^2\#\overline{\mathbb{CP}^2}\#(S^2\times S^2)$。写出自由交格矩阵、签名和一个阻止自旋的整数类；解释为什么加入一块偶交格没有消除该障碍。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 在一个自旋四维流形中选择一条圈，其第一份法标架诱导不可填盘自旋圈。构造另一份能够用于二柄延伸的法标架（只需给同伦类构造）。说明为何两份不可能同时允许延伸。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 取 $M=S^1\times S^3$，选任意自旋结构并沿第一因子代表圈进行相容自旋手术。计算出边界流形的 $\pi_1,\chi,b_2,\sigma$，说明可据此称它为整数同调四维球面，但不能单凭这些量称其微分同胚于标准 $S^4$。

</div>
