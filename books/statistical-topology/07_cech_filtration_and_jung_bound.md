# 第七章　Čech 滤过与最小包围球的 Jung 界

三个点分别画出同样大的圆盘，可能每两个圆盘都相交，却没有一个点同时落在三个圆盘里。第五章的 Rips 复形只检查两两距离，所以在这种情形下就已经填入了三角形。Čech 复形则等到出现一个共同点才填面，两种方法因而会给出不同的环。这个差别并不是画图时的偶然：在欧氏空间里，它正由最小包围球的半径控制。本章从这个球的接触点出发，证明随维数变化的最优常数，再用几个有限点云直接读出条形码。

## 7.1 同一张边图，两种填面规则

设 $X\subset\mathbb R^d$ 是有限点集，$d\ge1$。沿用第一章的 Rips **直径**阈值 $\operatorname{VR}_s(X)$：非空 $\sigma\subset X$ 是其中的单形，当且仅当 $\operatorname{diam}(\sigma)\le s$。现在用**半径** $r$ 定义闭球 $\overline B(x,r)$、点云的闭偏移 $U_r(X)$ 和 Čech 复形：
$$
U_r(X)=\bigcup_{x\in X}\overline B(x,r),\qquad
\operatorname{Cech}_r(X)
  =\left\{\sigma\ne\varnothing:\sigma\subset X,\
       \bigcap_{x\in\sigma}\overline B(x,r)\ne\varnothing\right\}\cup\{\varnothing\}.
\tag{7.1}
$$
空单形不贡献普通同调。扩大 $r$ 会扩大单形族及偏移空间，因而分别形成滤过。负半径时约定偏移为空、各阶普通同调取零。

非空 $\sigma$ 的**最小包围半径**为
$$
R(\sigma)=\min_{z\in\mathbb R^d}\max_{x\in\sigma}|x-z|.
\tag{7.2}
$$
最小值存在，因为待最小化的函数连续且在 $|z|\to\infty$ 时趋于无穷。闭球的共同点就是一个可以用半径 $r$ 包住 $\sigma$ 的球心，所以 $\sigma$ 首次进入 Čech 滤过的时刻是 $R(\sigma)$，等号处即进入。两点的最小包围球以中点为心、半径等于两点距离的一半。因此 $\operatorname{Cech}_r(X)$ 与 $\operatorname{VR}_{2r}(X)$ 在每个 $r$ 上的顶点和边完全相同，零维持久模也完全一样。更高维的单形则要看整个集合是否同在一个球里。

## 7.2 哪些点把最小球撑住

**引理 7.1（最小球的支撑点）。** 给定非空有限 $\sigma$，最小包围球心 $c$ 唯一。若 $R=R(\sigma)$，则存在边界上的点 $x_1,\ldots,x_k\in\sigma$ 和正权 $\lambda_i$，满足
$$
1\le k\le d+1,\qquad
\sum_{i=1}^k\lambda_i=1,\qquad
c=\sum_{i=1}^k\lambda_i x_i,\qquad
|x_i-c|=R .
\tag{7.3}
$$
单用这些点做最小包围球，半径仍为 $R$。若 $\sigma$ 的仿射包只有 $q$ 维，$k$ 的上界可改成 $q+1$。

**证明。** 若 $c,c'$ 均为最优球心，由平行四边形恒等式的中点形式，对于每个 $x\in\sigma$，
$$
\left|x-\tfrac12(c+c')\right|^2
=\tfrac12|x-c|^2+\tfrac12|x-c'|^2-\tfrac14|c-c'|^2
\le R^2-\tfrac14|c-c'|^2.
$$
所以不同球心会产生更小的球，矛盾。

记处在最小球边界上的点集为 $E$。若 $c$ 不在 $\operatorname{conv}E$，取凸包中距 $c$ 最近的点 $p$，令 $w=p-c\ne0$。对任意 $x\in E$，沿 $p$ 到 $x$ 的线段取距离平方的一阶单侧导数，得 $\langle x-p,w\rangle\ge0$。所以 $\langle x-c,w\rangle\ge |w|^2$。将球心挪为 $c+\varepsilon w$，平方距离
$$
|x-c-\varepsilon w|^2
=|x-c|^2-2\varepsilon\langle x-c,w\rangle+\varepsilon^2|w|^2
$$
对每个 $x\in E$ 都严格减少；对其余点，本来有严格小于 $R^2$ 的余量，点数有限，$\varepsilon$ 充分小时仍保持小于。这样就缩小了半径，故 $c\in\operatorname{conv}E$。

取表示 $c$ 的最少个正权。若所取点仿射相关，有不全为零的实数 $\mu_i$ 使 $\sum_i\mu_i=0$、$\sum_i\mu_i x_i=0$。沿 $\lambda_i-t\mu_i$ 调权到最先有一项变零；因为 $\mu_i$ 有正有负，可取有限正 $t$，其余权保持非负。和与所表示的点都不变，却减少了正权数，矛盾。故这些点仿射无关，给出所需的维数界。最后，对任意试图包住支撑点的球心 $z$，
$$
\sum_i\lambda_i|x_i-z|^2=R^2+|c-z|^2,
\tag{7.4}
$$
因为展开后的一次项由重心关系抵消。至少有一项平方距离不小于 $R^2$，所以单用这些点也不能进一步缩球。

由此有一个检验整个 Čech 单形的办法：若所有至多 $d+1$ 个点的子集都能用半径 $r$ 包住，那么支撑子集也能，而它的最小半径正是全集的最小半径；故全集也能。这个有限见证不等于只查点对，除非仿射维数至多一。

## 7.3 直径给出的最佳半径界

**定理 7.2（Jung 锐界）。** 若 $\sigma\subset\mathbb R^d$ 是有限非空点集，$D=\operatorname{diam}(\sigma)$，则
$$
\frac D2\ \le\ R(\sigma)\ \le\ \sqrt{\frac{d}{2(d+1)}}\,D .
\tag{7.5}
$$
对任意 $d\ge1$，右边的系数都不能减小。

**证明。** 两个相距 $D$ 的点落在同一半径 $R$ 的球里，由三角不等式得 $D\le2R$。对上界，用 (7.3) 的支撑点。将向量 $x_i-c$ 展开平方，得到
$$
\begin{aligned}
R^2
 &=\sum_i\lambda_i|x_i-c|^2
 =\tfrac12\sum_{i,j}\lambda_i\lambda_j|x_i-x_j|^2\\
 &\le \tfrac{D^2}{2}\left(1-\sum_i\lambda_i^2\right)
 \le \tfrac{D^2}{2}\left(1-\tfrac1k\right)
 \le \tfrac{D^2}{2}\,\frac d{d+1}.
\end{aligned}
$$
倒数第二步是 $\sum_i\lambda_i^2\ge1/k$。为看最优性，在 $\mathbb R^{d+1}$ 中取 $x_i=e_i-\mathbf1/(d+1)$，$1\le i\le d+1$；它们位于坐标和为零的 $d$ 维超平面，互距 $\sqrt2$，距原点皆为 $\sqrt{d/(d+1)}$。原点是等权重心，照 (7.4) 即知它确是最优球心，所以有等号。较广的 Euclidean Rips–Čech 夹逼可对照 [Attali、Lieutier 与 Salinas 的工作 §2.1](https://hal.science/hal-00785072)。

**推论 7.3（尺度夹逼）。** 令 $c_d=\sqrt{2d/(d+1)}$。按本书的半径、直径约定，
$$
\operatorname{Cech}_r(X)
\ \subseteq\ \operatorname{VR}_{2r}(X)
\ \subseteq\ \operatorname{Cech}_{c_d r}(X).
\tag{7.6}
$$

**证明。** 第一个包含来自 $D\le2R$，第二个来自 (7.5)。对 $d=1$，两个夹逼的外端相同；对 $d\ge2$，正单形例说明右边的半径倍率是锐的。若点云都在 $q$ 维仿射空间，可将 $d$ 换为 $q$；单点云则两个复形始终相同。

夹逼由同一顶点集上的包含给出，可以逐尺度复合。例如从 $\operatorname{Cech}_r$ 经 $\operatorname{VR}_{2r}$ 到 $\operatorname{Cech}_{c_d r}$，正是原滤过的包含，另一方向经 $\operatorname{Cech}_{c_d r}$ 到 $\operatorname{VR}_{2c_d r}$ 也是如此。若将 Rips 按半径重记为 $r\mapsto\operatorname{VR}_{2r}$，在正尺度改用 $u=\log r$ 后，可以由这些包含得到大小为 $\log c_d$ 的交错：第一个包含再前移一个倍率，得到两边都向前移 $\log c_d$ 的箭头，单程、往返都由包含确定。这里是半径的乘法误差，不是任意点云都适用的固定长度误差。

**例题 7.4（等边三角形的空洞）。** 边长为 $\ell>0$ 的三个点，两种复形的边都在半径 $\ell/2$ 同时进入。Čech 要等到半径 $\ell/\sqrt3$ 的外接圆才填三角形；定理 7.2 的等号例给出这个半径确实最小。所以 $H_1$ 在 $[\ell/2,\ell/\sqrt3)$ 为同一根非零杆。而 Rips 在出现三条边的同时就填三角形，没有一维杆。这个差别不涉及不同的连通分支；两边仅因什么时候填面不同而给出不同的环。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 将点 $0,2,5,9$ 嵌入 $\mathbb R^3$ 的一条直线。给出每个非空子集进入 Čech 的半径，只用其最左和最右两点表达；再列出零维条形码，并说明该结果为何完全不受把点集放进三维而不是一维的影响。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 取三个点 $(-1,0),(1,0),(0,h)$，分别令 $h=1/2$ 和 $h=2$。从共同交点的条件或最小球的支撑点出发求最小包围半径，再给出两个点云的 Čech 一维条形码。不能对两种情形都直接把外接圆当最小球。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 对边长 $0<a\le b$ 的矩形四顶点，将两种滤过统一用球半径 $r$ 标尺，即比较 $\operatorname{Cech}_r$ 与 $\operatorname{VR}_{2r}$。证明在这个点云上两个复形在每个尺度相同，求 $H_0$ 与 $H_1$ 的条形码；若 $a=b$，说明重数怎样合并。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 对边长 $\ell$ 的正四面体四顶点，用最小包围球计算 Čech 中边、面、四顶点单形分别何时出现。取 $\mathbb F_2$ 系数，给出 $H_1$ 和 $H_2$ 的条形码，并解释为什么按半径重记的 Rips 在这两个次数下均无条。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 在定理 7.2 的正 $d$ 单形顶点集上再加有限个凸包的相对内部点。证明最小包围球和直径都不变，故等号并不要求整个点云只有 $d+1$ 点。再用例题 7.4 把等边三角形放大，证明不可能有一个与所有点云无关的加法常数，界住半径标尺下 Čech 与 Rips 一维条形码的瓶颈距离。

</div>
