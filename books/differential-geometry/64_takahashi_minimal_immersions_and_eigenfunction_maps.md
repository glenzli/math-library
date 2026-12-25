# 第六十四章　什么时候几条特征函数拼在一起，真的画出一张极小子流形

Hersch 界取等时，三个坐标函数恰好同谱，同时把原曲面画成一张圆球。但从一般的特征函数出发，映射的像未必还是球面，甚至可能会塌成低维曲线。若这张映射已保持内积，统一的特征方程却能强迫它落在某个球面，并把平均曲率条件一道确定下来。反过来，一个球面内的极小浸入，为什么它在欧氏空间的每个坐标又会服从同一个谱方程？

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
$H^S$ 切于球面且法于子流形；即使它为零，欧氏平均曲率仍有球本身的径向贡献。

## 64.2 Takahashi 判据与它的适用范围

**定理。** 给定 $\lambda>0$ 和上述等距浸入 $F$。$\Delta_g F=-\lambda F$ 当且仅当 $F$ 的像在半径 $\sqrt{m/\lambda}$ 的原点球面内，且 $F$ 作为到该球面的浸入为极小。这里要求坐标满足同一方程，允许其中某些坐标恒为零。

**证明。** 若 $\Delta_g F=-\lambda F$，由 (64.1) 和 $\lambda>0$，$F$ 法于切空间。因此 $X(|F|^2)=2\langle dF(X),F\rangle=0$，连通性给 $|F|^2$ 常值。使用 $\sum_i|dF(e_i)|^2=m$，
$$
 0=\Delta_g|F|^2=2|dF|^2+2\langle F,\Delta_g F\rangle=2m-2\lambda |F|^2 .
$$
故 $|F|^2=m/\lambda$。立刻由 (64.2) 得 $H^S=0$。反过来，若 $F$ 落在此球面且 $H^S=0$，(64.2) 给 $\Delta_g F=-(m/R^2)F=-\lambda F$。

例如令 $p,q\ge1$，$r^2+s^2=1$。标准积嵌入
$$
 S^p(r)\times S^q(s)\longrightarrow S^{p+q+1}(1),\qquad (x,y)\longmapsto(x,y)
$$
保持诱导积度量。由第三十九章的球面谱与乘积 Laplace 公式，$x$ 块坐标的特征值为 $p/r^2$，$y$ 块为 $q/s^2$。判据说明极小恰在二者都等于 $p+q$ 时成立，也就是 $r^2=p/(p+q)$、$s^2=q/(p+q)$。这样，同一个尺度条件可以由曲率算出，也可以由两组坐标的谱值匹配读出。

## 64.3 不知道是否等距时，能推出什么

令 $U:(M,g)\to S_R^{N-1}$ 为任意光滑映射，用紧支撑变分定义调和性，即 $E(U)=\frac12\int_M |dU|^2\,dV_g$ 对所有球面切向变分的一阶导数为零；若 $M$ 非紧，只用包含该变分支撑的紧区域上的能量。对沿 $U$ 的紧支撑球面切向场 $W$，局部可用归一化 $R(U+tW)/|U+tW|$ 实现此速度。对能量求导、再分部积分，得一阶项 $-\int_M\langle\Delta_g U,W\rangle\,dV_g$。因此调和等价于 $\Delta_g U$ 垂直于目标球面的切空间。因 $|U|^2=R^2$，乘积法则计算它的径向系数，于是
$$
 U\text{ 调和}\quad\Longleftrightarrow\quad
 \Delta_g U=-\frac{|dU|^2}{R^2}\,U .
 \tag{64.3}
$$

若这些坐标已满足同一特征方程 $-\Delta_g U=\lambda U$，$\lambda>0$，则比较内积 $\langle\Delta_g U,U\rangle$ 可知 $|dU|^2=\lambda R^2$，故 $U$ 调和且能量密度恒定。但恒定的是微分的**平方范数之和**，不代表各切向伸缩相等。若再加上弱保角条件 $U^*g_{S_R}=\ell^2 g$（这里允许 $\ell=0$），则 $m\ell^2=\lambda R^2$，所以 $\ell^2$ 是正的常数，映射实际为浸入。改用度量 $\ell^2 g$ 后，它便是等距浸入，算子变为 $\Delta_g/\ell^2$；上一节判据给出极小性。没有这一额外条件，就只能得到到球面的调和映射，不能直接称为极小浸入。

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
