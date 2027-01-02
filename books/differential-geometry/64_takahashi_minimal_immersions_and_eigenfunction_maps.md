# 第六十四章　什么时候几条特征函数拼在一起，真的画出一张极小子流形

Hersch 不等式的等号情形表明，若干共同特征值的特征函数可用于描述圆球度量。对于一般等距浸入，共同的坐标特征方程可以确定像所在的球面半径及其极小性；反之，球面内的极小浸入也满足相应的共同特征方程。本章证明 Takahashi 判据，并区分到球面的调和映射、保角浸入与等距极小浸入。

## 64.1 对位置向量取 Laplace，读出欧氏平均曲率

设 $F:(M^m,g)\to\mathbb R^N$ 是光滑等距浸入，$M$ 连通，$1\le m<N$，不要求完备或紧；$\Delta_g F$ 表示对 Euclidean 坐标逐一作用的 Laplace 算子。按第四十一章的 Gauss 公式，Euclidean 第二基本形式为
$$
 B^{\mathbb R}(X,Y)=D_X(dF(Y))-dF(\nabla_XY)
$$
（$D$ 是 Euclidean 联络沿 $F$ 的拉回），取值在浸入的法丛。欧氏平均曲率向量取迹的平均 $H^{\mathbb R}=m^{-1}\operatorname{tr}_g B^{\mathbb R}$。对 $g$ 的一组局部正交规范标架取迹，得到
$$
 \Delta_g F
   =\sum_{i=1}^m[D_{e_i}(dF(e_i))-dF(\nabla_{e_i}e_i)]
   =m H^{\mathbb R}.
 \tag{64.1}
$$
特别地，$\Delta_g F$ 处处垂直于浸入的切空间。

若 $F$ 落在以原点为中心的半径 $R>0$ 球面 $S_R^{N-1}$ 上，再设 $H^S=m^{-1}\operatorname{tr}_g B^S$ 为它作为球面内子流形的平均曲率向量。球面的外法向为 $F/R$。若 $Y$ 是沿 $F$ 的球面切场，$Y\cdot F=0$，所以 $D_XY$ 的径向分量为 $-\langle Y,dF(X)\rangle F/R^2$。将此分解用于 $dF(Y)$，并代入 Gauss 公式，
$$
 B^{\mathbb R}(X,Y)=B^S(X,Y)-g(X,Y)\frac{F}{R^2},
 \qquad
 \Delta_g F=m H^S-\frac{m}{R^2}F.
 \tag{64.2}
$$
$H^S$ 切于球面而法于子流形。即使该球面内的平均曲率向量为零，欧氏平均曲率仍包含球面本身产生的径向项。

## 64.2 Takahashi 判据与它的适用范围

**定理。** 给定 $\lambda>0$ 和上述等距浸入 $F$。$\Delta_g F=-\lambda F$ 当且仅当 $F$ 的像在半径 $\sqrt{m/\lambda}$ 的原点球面内，且 $F$ 作为到该球面的浸入为极小。这里要求坐标满足同一方程，允许其中某些坐标恒为零。

**证明。** 若 $\Delta_g F=-\lambda F$，由 (64.1) 和 $\lambda>0$，$F$ 法于切空间。因此 $X(|F|^2)=2\langle dF(X),F\rangle=0$，连通性给 $|F|^2$ 常值。使用 $\sum_i|dF(e_i)|^2=m$，

若 $M$ 非紧，常长度的结论来自逐点法向性与连通性，无需积分、完备性或谱的离散性。由浸入的等距性，$|dF|^2=m>0$，也排除了零常值映射。
$$
 0=\Delta_g|F|^2=2|dF|^2+2\langle F,\Delta_g F\rangle=2m-2\lambda |F|^2 .
$$
故 $|F|^2=m/\lambda$。立刻由 (64.2) 得 $H^S=0$。反过来，若 $F$ 落在此球面且 $H^S=0$，(64.2) 给 $\Delta_g F=-(m/R^2)F=-\lambda F$。

例如令 $p,q\ge1$，$r,s>0$ 且 $r^2+s^2=1$。标准积嵌入
$$
 S^p(r)\times S^q(s)\longrightarrow S^{p+q+1}(1),\qquad (x,y)\longmapsto(x,y)
$$
该映射保持诱导的积度量。由第三十九章的球面谱与乘积 Laplace 公式，$x$ 块坐标的特征值为 $p/r^2$，$y$ 块为 $q/s^2$。Takahashi 判据表明极小性等价于二者均为 $p+q$，即 $r^2=p/(p+q)$、$s^2=q/(p+q)$。由此可用两组坐标的共同特征值确定积浸入的极小尺度条件。

## 64.3 不知道是否等距时，能推出什么

令 $U:(M,g)\to S_R^{N-1}$ 为任意光滑映射，用紧支撑变分定义调和性，即 $E(U)=\frac12\int_M |dU|^2\,dV_g$ 对所有球面切向变分的一阶导数为零；若 $M$ 非紧，只用包含该变分支撑的紧区域上的能量。对沿 $U$ 的紧支撑球面切向场 $W$，局部可用归一化 $R(U+tW)/|U+tW|$ 实现此速度。对能量求导、再分部积分，得一阶项 $-\int_M\langle\Delta_g U,W\rangle\,dV_g$。因此调和等价于 $\Delta_g U$ 垂直于目标球面的切空间。因 $|U|^2=R^2$，乘积法则计算它的径向系数，于是

若允许 $M$ 具有边界，调和性在这里由内部紧支撑的变分定义，避免附加自然边界条件；相应偏微分方程在内部成立，并由光滑性延拓至边界。对于非紧流形，变分的能量差和积分都限制在包含支撑的紧区域。
$$
 U\text{ 调和}\quad\Longleftrightarrow\quad
 \Delta_g U=-\frac{|dU|^2}{R^2}\,U .
 \tag{64.3}
$$

若各坐标满足同一特征方程 $-\Delta_g U=\lambda U$，$\lambda>0$，则取内积 $\langle\Delta_g U,U\rangle$ 得 $|dU|^2=\lambda R^2$，故 $U$ 调和且能量密度恒定。但恒定的是微分的平方范数之和，不能推出各切向伸缩相同。若另满足弱保角条件 $U^*g_{S_R}=\ell^2 g$（允许 $\ell=0$），则 $m\ell^2=\lambda R^2$，故 $\ell^2$ 为正常数，映射实际为浸入。改用度量 $\ell^2 g$ 后，它成为等距浸入，Laplace 算子变为 $\Delta_g/\ell^2$；由上一节判据可知该浸入极小。若不具备这一额外条件，仅能推出到球面的调和映射。

在弱保角情形，$\ell^2=\lambda R^2/m>0$，改用 $\widetilde g=\ell^2g$ 后 $-\Delta_{\widetilde g}U=(\lambda/\ell^2)U=(m/R^2)U$。这是 Takahashi 判据所需的准确共同特征值；无需假定它为首个正特征值。

## 习题

<div data-mb-exercise="ch64-ex01">

**练习 64.1。** 若闭连通正维流形等距浸入 $\mathbb R^N$，证明不可能满足 $\Delta_g F=-\lambda F$ 且 $\lambda\le0$。说明为何删掉紧性后，$\lambda=0$ 情形确实可以出现。

</div>

<div data-mb-exercise="ch64-ex02">

**练习 64.2。** 将积例中的目标从单位球改为半径 $R$ 的球。求半径 $r,s$ 的极小条件，并直接用乘积球谐谱求该极小积的首个正 Laplace 特征值。

</div>

<div data-mb-exercise="ch64-ex03">

**练习 64.3。** 对整数 $k\ge2$，令
$$
 F(u,v)=2^{-1/2}(\cos(ku),\sin(ku),\cos v,\sin v)
$$
从 $\mathbb R^2/(2\pi\mathbb Z)^2$ 映到单位 $S^3$。以诱导度量使其等距浸入；求它的坐标共同特征值与流形本身的首个正特征值，说明二者为何不同。

</div>

<div data-mb-exercise="ch64-ex04">

**练习 64.4。** 在标准平坦方环面 $(\mathbb R/2\pi\mathbb Z)^2$ 上，令 $U(u,v)=(\cos u,\sin u)$ 到单位圆。验证坐标满足同一正特征方程且 $U$ 调和，但这个 $U$ 不是保角浸入。

</div>

<div data-mb-exercise="ch64-ex05">

**练习 64.5。** 单位 $S^2\subset\mathbb R^3$ 上定义 $F(x)=\sqrt{3/2}(xx^{\mathsf T}-I/3)$，目标取实迹零对称 $3\times3$ 矩阵的 Euclidean 空间，以 $\langle A,B\rangle=\operatorname{tr}(AB)$ 作内积。计算像的半径和拉回度量，检查共同的坐标特征方程，证明这给出一个极小浸入。它是单射吗？

</div>

[查看本章题解](SOLUTIONS.md#第六十四章)
