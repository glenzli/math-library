# 第十六章　沿分割线变换特征叶，哪些数据不会动

已经知道，接触凸曲面上的分割线与特征叶不是一回事。只画一条分割线，并不能从中恢复每条特征叶的模样；事实上，可以让特征叶发生连续变化，同时让分割线上的点一动不动。另外，沿这几条线把曲面剪成正、负两区，就能用两区 Euler 示性数之差读出一个整数，即接触平面束在整张曲面上的 Euler 数。本章把这两个事实放进同一个乘积模型来证明。

## 16.1　固定一条分割数据，插值仍是接触形式

令 $\Sigma$ 为闭定向曲面，$r$ 为乘积 $\Sigma\times\mathbb R$ 的纵坐标。给定函数 $u$ 和一形式 $\beta_0,\beta_1$，假定两份
$$
\mathcal A_j=u\,d\beta_j+\beta_j\wedge du,\qquad j=0,1,
$$
都是正面积形式。在此节始终保留同一个 $u$，以 $\tau\in[0,1]$ 表示变形参数，取
$$
\beta_\tau=(1-\tau)\beta_0+\tau\beta_1,\qquad
\alpha_\tau=u\,dr+\beta_\tau .
$$
由于 $\mathcal A_\tau=(1-\tau)\mathcal A_0+\tau\mathcal A_1$，每个 $\alpha_\tau$ 都是接触形式。分割集始终是 $\Gamma=u^{-1}(0)$，但 $\ker\beta_\tau$ 在两区可以变化很大。插值不能无条件让 $u$ 也变：那样正性式里会出现两组混合项。

**定理 16.1（同一函数的乘积柔性）。** 在上述乘积模型里，有一族光滑嵌入 $i_\tau:\Sigma\to\Sigma\times\mathbb R$，从零截面开始。每个 $i_\tau$ 的像是一个关于 $\Sigma$ 的图像，且 $i_\tau^*\alpha_0$ 是 $\beta_\tau$ 的正倍数。底面投影 $\Sigma\to\Sigma$ 是从恒等开始的微分同胚族，并逐点固定 $\Gamma$。因此，这是在**固定的**接触结构 $\ker\alpha_0$ 中通过移动曲面实现特征叶的变化。

**证明。** 令 $\xi_\tau=\ker\alpha_\tau$。接触条件使 $d\alpha_\tau$ 在二维平面 $\xi_\tau$ 上非退化。唯一选出 $V_\tau\in\xi_\tau$，满足
$$
d\alpha_\tau(V_\tau,W)=-\partial_\tau\alpha_\tau(W)
\quad\text{对所有 }W\in\xi_\tau. \tag{16.1}
$$
等式由可逆的二维线性系统给出光滑场，且所有系数不依赖 $r$，故解也不依赖 $r$。其流 $\Psi_\tau$ 因此有形式
$$
\Psi_\tau(x,r)=\bigl(\psi_\tau(x),\,r+g_\tau(x)\bigr).
$$
底面是紧曲面，底面速度及纵向速度在整个 $\tau$ 区间有界；先解底面常微分方程，再积纵向速度，便知流在整个乘积上存在到 $\tau=1$。

由 $\alpha_\tau(V_\tau)=0$ 与 Cartan 公式，$\partial_\tau\alpha_\tau+\mathcal L_{V_\tau}\alpha_\tau$ 在 $\xi_\tau$ 上为零，因而等于某个标量函数乘 $\alpha_\tau$。对拉回形式求导并解标量常微分方程，得到
$$
\Psi_\tau^*\alpha_\tau=\lambda_\tau\alpha_0,\qquad \lambda_\tau>0 .
$$
若 $x\in\Gamma$，有 $\partial_r\in\xi_\tau$。将 $W=\partial_r$ 代入（16.1）得 $du(V_\tau)=0$，因为 $d\alpha_\tau(V_\tau,\partial_r)=du(V_\tau)$ 而 $\partial_\tau\alpha_\tau(\partial_r)=0$。同时 $V_\tau\in\xi_\tau$ 给出 $\beta_\tau(V_\tau)=0$。在 $\Gamma$ 上 $\beta_\tau$ 与 $du$ 独立，所以 $V_\tau$ 的底面分量为零，$\psi_\tau$ 遂逐点固定 $\Gamma$。

取 $i_\tau(x)=\Psi_\tau^{-1}(x,0)$。它的底面投影为 $\psi_\tau^{-1}$，故其像是图像；把拉回等式沿 $i_\tau$ 拉回就得 $\beta_\tau=(\lambda_\tau\circ i_\tau)i_\tau^*\alpha_0$。$\square$

这里用的是整个不变乘积模型，底面允许再参数化。若给定的实际流盒只有有限厚度，不能从这个证明断言一个任意大的变形都仍在该流盒里；小变形可以用（16.1）的连续依赖把纵向位移控制在给定厚度内。这是固定 $u$ 的版本；更一般的接触凸曲面柔性可对照 [Giroux 的原文](https://doi.org/10.1007/BF02566670)。

## 16.2　把接触平面束的 Euler 数拆成两个曲面数

对闭定向曲面，沿用上一章用 $\partial_r$ 和接触三维取向确定的底面取向。取 $R_+=\{u\ge0\}$、$R_-=\{u\le0\}$，它们都是紧曲面（允许不连通），公共边界是 $\Gamma$。把接触平面束 $\xi=\ker(u\,dr+\beta)$ 以 $d\alpha|_\xi$ 定向。Euler 类的评价 $\langle e(\xi),[\Sigma]\rangle$ 等于 $\xi|_\Sigma$ 的一个截面所有孤立零点的有向指数之和。

**定理 16.2。** 在上述约定下，
$$
\langle e(\xi),[\Sigma]\rangle=\chi(R_+)-\chi(R_-). \tag{16.2}
$$

**证明。** 取曲面向量场 $X$ 由 $\iota_X\sigma=\beta$ 定义。因为 $\beta(X)=\sigma(X,X)=0$，它沿零截面也可看成 $\xi$ 的截面。在 $\Gamma$ 上它非零并由 $R_+$ 指向 $R_-$。因此可以在两个区域的内部把它微扰成仅有孤立零点的切向量场 $X'$，在整片边界附近仍与 $X$ 一致。

真正用作 $\xi$ 截面的微扰要加上纵分量：在 $u\ne0$ 处，切向量 $v$ 的唯一提升是
$$
\widehat v=v-\frac{\beta(v)}{u}\partial_r.
$$
它把未扰动的 $X$ 提升成原来的 $X$，故在边界邻域可直接令截面等于 $X$，没有除以零的问题。对一组按底面定向的基 $(v,w)$，计算
$$
d\alpha(\widehat v,\widehat w)=\frac{\mathcal A(v,w)}{u}.
$$
也就是说，提升在正区保纤维取向，在负区反纤维取向。截面的零点不会因提升而增删，但负区里的每个指数必须反号。

按曲面的切束方向记指数，$X'$ 在 $R_+$ 的边界向外，故带边界的 Poincaré–Hopf 定理给出指数和 $\chi(R_+)$。在 $R_-$ 的边界 $X'$ 向内，换成 $-X'$ 就向外；在二维中纤维变换 $-\mathrm{id}$ 保取向，所以这个变化不改切束指数，指数和为 $\chi(R_-)$。对后者再应用由 $u<0$ 得到的纤维反向，公式即成立。$\square$

**例 16.3。** 对例 15.5 的标准球面，两个区域都是圆盘，评价为 $1-1=0$。环面的平行分割例中，两区都是若干圆环的并，评价同样为零。这两例有很不一样的分割线，但整数可以相同；公式并不反过来从 Euler 数恢复分割线。

**例 16.4（同一张球面上的多条纬线）。** 在单位 $S^2$ 上，用高度 $z$ 和经度 $\varphi$，以 $\sigma=dz\wedge d\varphi$ 定向；该形式是标准球面面积形式的负号，并可延拓过两极。给定正整数 $m$，定义
$$
\Theta(z)=\frac{m\pi}{2}(z+1),\qquad
u=\cos\Theta,\qquad \beta=\sin\Theta\,d\varphi .
$$
在两极，$\sin\Theta$ 都为零，且 $\sin\Theta/(1-z^2)$ 光滑延伸。因此 $\beta$ 等于这个光滑商乘 $x\,dy-y\,dx$ 的限制，确实延伸为光滑一形式。在非极点，$\mathcal A=(m\pi/2)\sigma$，由连续性该式在极点仍成立。于是分割集由 $m$ 条纬线组成。其间的带状区域都是圆环，对 Euler 差没有贡献；最南端的圆盘为正，最北端圆盘的符号是 $(-1)^m$。所以（16.2）等于 $1+(-1)^m$。例如 $m=2$ 时，尽管底面还是球面，接触平面在其上的 Euler 数已经是 $2$。

## 习题

[查看本章题解](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**16.1** 在形式 $\alpha_0=u\,dr+\beta_0$ 的乘积中，要求图像的参数化严格为 $x\mapsto(x,f(x))$，且限制一形式恰好为 $\beta_1$，不只同核。设 $\Gamma$ 是正则零集，证明它等价于 $(\beta_1-\beta_0)/u$ 能延伸成恰当一形式。对例 15.6，令 $\beta_1=\beta_0+u\,dy$，核对接触条件，判断是否存在这样的图像。

</div>

<div data-mb-exercise="ch16-ex02">

**16.2** 在例 15.6 中取 $\alpha_\tau=\cos(kx)\,dr+\sin(kx)\,dy+\tau c\,dx$，其中 $c$ 是常数。显式求（16.1）的 $V_\tau$ 和 $\Psi_\tau$，验证拉回缩放因子在此例为 $1$。给出 $i_1=\Psi_1^{-1}|_{r=0}$ 的参数式，并直接算它的限制一形式。

</div>

<div data-mb-exercise="ch16-ex03">

**16.3** 若分割集只有一条圆，将连通曲面分为两个各有一条边界、属分别为 $g_+,g_-$ 的区域，求 Euler 评价和总属。若只把横穿场改成反向的场，并仍按本章约定为底面定向，分别说明两个区域标签与评价如何改变。

</div>

<div data-mb-exercise="ch16-ex04">

**16.4** 例 16.4 中将 $\beta$ 换成 $\sin\Theta\,d\varphi+\eta\,dz$，其中 $\eta\ne0$。证明接触正性和分割集不变，并证明特征场只在两极消失，在两极的**切束**指数均为 $+1$。再独立用接触束的取向计算 Euler 评价。

</div>

<div data-mb-exercise="ch16-ex05">

**16.5** 假设一张闭属 $g$ 的连通凸曲面的 $R_+$ 恰是 $d\ge1$ 个圆盘的并，$R_-$ 连通。用粘合公式求 $R_-$ 的属和 Euler 评价。进一步证明对任意闭定向凸曲面，Euler 评价都是偶数；这里只要求已经存在这样的凸曲面，不需构造某个指定环境中的实现。

</div>
