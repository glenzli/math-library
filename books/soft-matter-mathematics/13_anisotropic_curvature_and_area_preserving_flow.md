# 第十三章　界面一边放松一边守住面积，会往哪边走

上一章辨认出固定面积下最省能量的 Wulff 形。这还没说明局部变形的方向：边界哪一截该往外，哪一截该往里，整体又怎样做到面积不变？如果用普通曲率来驱动，模型只能感知形状的弯曲，却看不见边界法向本身有多昂贵。本章从支撑函数的微小变化直接算出各向异曲率，给出一个保面积的耗散法则，再检查平衡点附近哪些变化确实要付能量、哪些只是把整块区域挪了位置。

## 13.1 垂直推动边界时的局部代价

沿用[第十二章](12_planar_wulff_shape_from_support_functions.md)的光滑正曲率凸域。记 $\Gamma(\theta)=\gamma(\theta)+\gamma''(\theta)>0$，$\rho=h+h''>0$，以及普通曲率 $\kappa=1/\rho$。考虑一个随时间光滑变化、在指定区间内保持正曲率的曲线族。符号 $V$ 表示沿外法向的速度，$V>0$ 向外扩张。法向角固定时，支撑点的切向位移不改变 $x\cdot n$，所以 $h_t=V$。

**命题 13.1（面积与各向异能量的一阶变分）。** 令 $\kappa_\gamma=\Gamma\kappa$，则
$$
\frac{d}{dt}|K_t|=\int_{\partial K_t}V\,ds,\qquad
\frac{d}{dt}P_\gamma(K_t)=\int_{\partial K_t}\kappa_\gamma V\,ds.
$$

**证明。** 第十二章给面积为 $Q(h,h)$、能量为 $2Q(h,\gamma)$。因为 $Q$ 对称，导数分别为 $2Q(h,h_t)$ 与 $2Q(\gamma,h_t)$，经分部积分化为 $\int\rho V\,d\theta$ 与 $\int\Gamma V\,d\theta$。再用 $ds=\rho\,d\theta$，即得两式。各向异曲率不只是 $\gamma\kappa$；法向改变还给出了 $\gamma''\kappa$。

## 13.2 不许面积变化时，能量如何下降

在界面上定义普通弧长平均
$$
\overline\kappa_\gamma=
\frac{\int_{\partial K_t}\kappa_\gamma\,ds}
     {\int_{\partial K_t}ds}.
$$
取法向速度 $V=\overline\kappa_\gamma-\kappa_\gamma$。这对应以 $L^2(ds)$ 作为界面速度的二次成本，将降能方向投影到零平均的可行方向；这里使用的是单位迁移率，若另给方向相关的迁移率，投影形式也会改变。

**定理 13.2（保面积流的耗散与平衡形）。** 对任何满足此法向速度律的光滑正曲率解族，面积恒定，且
$$
\frac{d}{dt}P_\gamma(K_t)
=-\int_{\partial K_t}(\kappa_\gamma-\overline\kappa_\gamma)^2\,ds.
$$
一个光滑正曲率凸域静止当且仅当它是平移并缩放后的 $W_\gamma$。

**证明。** 速度的弧长平均为零，所以命题 13.1 直接给面积恒定。计算能量导数时，将 $\kappa_\gamma$ 分解成其平均值与偏差，平均值项乘 $\int Vds=0$，其余是所列负平方。静止等价于 $\kappa_\gamma$ 常值；这个常值为正，记为 $1/\sigma$。于是 $h+h''=\sigma\Gamma$，解线性周期方程得到 $h=\sigma\gamma$ 加一次谐波。按第十二章，这正是平移与缩放；反向代入立刻满足静止条件。这里说的是已有光滑解的能量账，并未证明从任意初形能永远存在、变得光滑或收敛。

## 13.3 固定面积下，平衡形没有「免费变形」

设平衡支撑函数 $h_*=\sigma\gamma+\ell$，其中 $\sigma>0$、$\ell$ 为一次谐波。方向 $p$ 若来自固定面积曲线族，必有 $\int p\Gamma\,d\theta=0$，即 $Q(p,\gamma)=0$。称这样的 $p$ 为面积约束的切向方向。

**定理 13.3（面积约束下的二阶代价）。** 设光滑的固定面积扰动族在 $t=0$ 取 $h_*$，且一阶扰动为 $p=h_t|_{0}$。则
$$
\frac{d^2}{dt^2}P_\gamma(K_t)\Big|_{t=0}
=-\frac{2}{\sigma}Q(p,p)\ge0.
$$
取等当且仅当 $p$ 只含一次谐波，也就是无穷小平移。

**证明。** 考虑增广能量 $P_\gamma-\sigma^{-1}|K|$；在 $h_*$ 的一阶变分对任意方向 $q$ 为 $2Q(\gamma-\sigma^{-1}h_*,q)=0$，因一次谐波在 $Q$ 的核内。故沿任一给定 $p$，曲线族的二阶加速度不进公式，二阶变分只剩 $-2Q(p,p)/\sigma$。对固定面积族，这就是能量的二阶导。

要证符号，可用第十二章中的分解 $Q(p,\gamma)/\pi=m_pm_\gamma-\langle p,\gamma\rangle_-$。记 $\|k\|_-=\sqrt{\langle k,k\rangle_-}$，由等面积切向条件与 Cauchy–Schwarz，
$$
|m_p|\le\frac{\|\gamma\|_-}{m_\gamma}\|p\|_-,\qquad
-Q(p,p)\ge\pi\left(1-\frac{\|\gamma\|_-^2}{m_\gamma^2}\right)\|p\|_-^2 .
$$
括号严格为正，因为 $Q(\gamma,\gamma)=|W_\gamma|>0$ 且 $m_\gamma>0$。若取等于零，$p$ 没有高频，条件又强迫均值为零，只剩一次谐波；反方向显然给零。

**例 13.4（圆的线性模式）。** 若 $\gamma=1$，平衡半径为 $R$，令 $h=R+p$ 取一阶。此时 $\kappa=1/R-(p+p'')/R^2$，平均曲率为 $2\pi/\int h\,d\theta$，线性化后 $p_t=(p+p''-\langle p\rangle)/R^2$，其中 $\langle p\rangle$ 是角度平均。面积切向条件是 $\langle p\rangle=0$；第 $j$ 次谐波以指数 $(1-j^2)/R^2$ 演化。于是平移模式中性，而椭圆状 $j=2$ 的小变形在线性模型中衰减。它不等同于非线性流的定量收敛定理。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 给定 $Q(p,\gamma)=0$ 与 $h_*=\sigma\gamma$。构造形如 $h_\epsilon=s(\epsilon)\gamma+\epsilon p$ 的路径，令它精确保面积，并直接展开其能量到二阶，核对定理 13.3。

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 取 $\gamma=1+\epsilon\cos2\theta$、$|\epsilon|<1/3$，且 $h=\sigma\gamma$。给出普通曲率与各向异曲率；说明能量权为何使一个普通曲率不恒定的形状也静止。

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 在例 13.4 的圆附近，取线性初扰动 $p(0,\theta)=a\cos 2\theta+b\sin\theta$。求完整线性解并分别解释两项。

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 在一般 Wulff 形 $h_*=\sigma\gamma$ 周围，计算保面积流的线性化。证明它保持条件 $\int p\Gamma=0$，并证明在满足此条件的扰动中，零模恰是一次谐波。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 若改为不保面积的速度律 $V=-\kappa_\gamma$，求面积与能量变化率。再取 $\gamma=1$ 和圆形初始界面，求半径直到消失的明确公式。

</div>
