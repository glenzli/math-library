# 第二十章　Laurent 系数为何会把多圆环的缺口填上

一个多圆环要求各坐标的半径独立变化，第三章的 Laurent 积分适合这种直积。若只给两条相交的圆环管道，整个域不是直积，但在相交处仍能认出同一组系数。更进一步，把半径取对数后，系数的估计可以沿线段插值，自动填入原先没有的环面。本章证明任意连通的 Reinhardt 域都出现这种延拓，并用一条斜边算出共同延拓确切能走到哪里。

## 20.1　不同小多圆环的数据能粘起来

只在 $(\mathbb C^*)^n$ 内讨论，其中 $\mathbb C^*=\mathbb C\setminus\{0\}$。记
$$
\operatorname{Log}(z)=(\log|z_1|,\ldots,\log|z_n|),\qquad
T_x=\{z:\operatorname{Log}(z)=x\}.
$$
一个 Reinhardt 域 $D$ 是对逐坐标旋转不变的连通开集；因此 $D=\operatorname{Log}^{-1}(U)$，其中 $U=\operatorname{Log}(D)$ 是 $\mathbb R^n$ 中的连通开集。这里不假定 $U$ 凸。对 $\alpha\in\mathbb Z^n$，$z^\alpha$ 表示 $\prod_{j=1}^n z_j^{\alpha_j}$，负幂在所选空间内同样全纯。

**引理 20.1（全局系数）。** 若 $f\in\mathcal O(D)$，对所有 $x\in U$，环面积分
$$
c_\alpha=(2\pi)^{-n}\int_{[0,2\pi]^n}
 f(e^{x+i\theta})\,e^{-\langle\alpha,x+i\theta\rangle}\,\mathrm d\theta
$$
与 $x$ 无关，$\sum_{\alpha\in\mathbb Z^n}c_\alpha z^\alpha$ 在 $D$ 的每个紧集上一致绝对收敛到 $f$。这里向量指数指逐坐标取指数。

**证明。** 任取 $x\in U$，它有一个完全落在 $U$ 的开直积盒；其逆像是多圆环。由[第三章](03_holomorphic_functions_on_reinhardt_regions.md)的多圆环 Laurent 公式，上述积分在这只盒子上是同一个系数，级数也局部一致绝对收敛到 $f$。因此每个积分作为 $x$ 的函数在 $U$ 局部常值；连通性使它全局常值。若 $K\subset D$ 紧，用有限个小闭多圆环覆盖 $K$，每个都装在对应的开多圆环内；各自对项取上确界得到可求和的上界，有限和也可求和。故统一后的级数在整个 $K$ 上绝对且一致。$\square$

令 $M_f(x)=\max_{T_x}|f|$。积分还给基本界
$$
|c_\alpha|e^{\langle\alpha,x\rangle}\le M_f(x).
\tag{20.1}
$$
当 $\alpha_j$ 为负时，向较小半径移动才会加强这项的衰减估计；因此取各坐标盒角时要按符号选，而不能对所有项只用最大的半径。

## 20.2　凸组合后的估计仍够求和

**定理 20.2（对数凸延拓）。** 每个 $f\in\mathcal O(D)$ 都唯一延拓到
$$
D_{\mathrm{lc}}=\operatorname{Log}^{-1}\bigl(\operatorname{conv}U\bigr),
$$
且延拓由同一组 Laurent 系数给出。$\operatorname{conv}$ 是有限凸组合构成的凸包，不取闭包。

**证明。** 固定 $\bar x=\sum_{j=1}^h t_jx^{(j)}$，其中 $x^{(j)}\in U$、$t_j>0$、$\sum_jt_j=1$。取 $\delta>0$，使对所有 $j$ 与符号向量 $\sigma\in\{-1,1\}^n$，$x^{(j)}+\delta\sigma$ 仍在 $U$。有限个对应环面上的 $|f|$ 有共同上界 $A\ge1$。对任一 $\alpha$，选 $\sigma$ 使 $\langle\alpha,\sigma\rangle=|\alpha|_1=\sum_i|\alpha_i|$。把式 (20.1) 应用于这些角点并取权重为 $t_j$ 的几何平均，得
$$
|c_\alpha|e^{\langle\alpha,\bar x\rangle}\le A e^{-\delta|\alpha|_1}.
$$
$c_\alpha=0$ 时该式直接成立；其他项的几何平均正好保留一份 $|c_\alpha|$。当 $|y-\bar x|_\infty<\delta/2$，指数的增量至多为 $\delta|\alpha|_1/2$，所以每项由 $A e^{-\delta|\alpha|_1/2}$ 控制。这组界可求和，因为它的全体和是 $n$ 个双边几何级数的积。故 Laurent 级数在附近绝对且一致收敛，给出全纯函数。

凸包是开集：在任一凸表示中，随一个正权重点在 $U$ 略微移动，得到和附近的一只开球。凸包也连通，由连续的半径和相位路径可知其环面逆像连通。级数在 $D$ 上与 $f$ 一致；恒等原理给唯一性。$\square$

这不是任意域的解析延拓法；证明依赖全旋转对称性以及在各坐标都非零的空间取 Laurent 幂。经典的对数凸 Reinhardt 理论可参见 [Harold P. Boas, Several Complex Variables, 2005 年 3 月 1 日讲义](https://haroldpboas.gitlab.io/courses/650-2005a/mar01.pdf#page=3)。

## 20.3　斜边从两个直角域中出现

设 $n=2$，用 $x,y$ 记两个对数坐标，取
$$
U=\{x<0,\ y<1\}\ \cup\ \{x<1,\ y<0\}.
$$
两个臂相交，故 $U$ 连通。其凸包为 $\{x<1,\ y<1,\ x+y<1\}$。一方面这些不等式在 $U$ 成立；另一方面，若点满足它们但不在 $U$，则 $x,y\ge0$。取 $\epsilon=(1-x-y)/2>0$，点 $(x,y)$ 正位于 $(1-\epsilon,-\epsilon)$ 和 $(-\epsilon,1-\epsilon)$ 之间；两个端点分别在 $U$ 的两臂。于是定理所填入的是被斜边截去一角的区域，而非整个半径大盒子。函数
$$
f(z_1,z_2)=\frac{1}{1-e^{-1}z_1z_2}
$$
在这个延拓域全纯，却沿 $z_1=z_2$ 的正实半径趋近 $(e^{1/2},e^{1/2})$ 时无界。统一填去两臂之间的缺口，并不等于可以越过新出现的每条边界。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 给一份 Laurent 系数族 $c_\alpha$。证明使 $\sum_\alpha|c_\alpha|e^{\langle\alpha,x\rangle}$ 有限的 $x$ 集合为凸集，并解释它为什么未必为开集。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 将第 20.3 节的两臂换成 $\{x<0,y<2\}\cup\{x<1,y<0\}$。写出凸包的三个严格线性不等式，找出一个在新斜边上的点和一个在那里不能全纯延拓的函数。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 对 $1/(1-z_1z_2)$，在 $|z_1z_2|<1$ 与 $|z_1z_2|>1$ 的两个区域分别写出 Laurent 系数。为什么两份系数不同不违反引理 20.1？

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 假设四个对数角点 $(\pm1,\pm2)$ 对应环面上的 $|f|$ 都不超过 $A$，且它们位于同一个连通 Reinhardt 域。估计 $|c_{(-2,3)}|$，并给出 $|x|\le1/2,|y|\le1$ 时的全体级数统一绝对和上界。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 设 $F(z)=\sum_{k\ge1}z^k/k^2$。证明其级数在 $z=1$ 绝对收敛，却不能全纯延拓过 $1$。说明为什么这不和定理 20.2 对开凸包的结论冲突。

</div>
