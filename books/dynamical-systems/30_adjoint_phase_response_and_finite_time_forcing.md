# 第三十章　不必把整张等时线画出来，也能算一推的相位响应

相位是沿周期运动走得多远，不是某个坐标轴的角度。一阵很弱的外推，沿着等时线的方向只有高阶影响，横穿等时线则会留下一阶偏移。要算这一阶量，只需知道沿周期轨迹相位函数的梯度。它不必由近邻许多长时间模拟差商估计：若相位在周期圈附近足够光滑，就能从线性化方程写出一个周期边值问题。下面再区分瞬时一推与整段弱输入；对后一项，只证明固定时间窗里的误差阶，不把它当成无穷长时间的锁相结论。

## 30.1　相位梯度要满足一条反向方程

设 $\dot x=F(x)$ 有非静止 $T$ 周期解 $\gamma(t)$，取 $\Omega=2\pi/T$。假定轨迹附近已有一个 $C^2$ 的圆值相位 $\Theta$，它沿原流以速度 $\Omega$ 增加；局部可选实值分支，不同分支相差 $2\pi$ 的整数倍，所以梯度相同。令
$$
 Z(t)=\nabla\Theta(\gamma(t)),\qquad A(t)=DF(\gamma(t)).
$$
该假定在[上一章的显式振子](29_stuart_landau_isochrons_and_asymptotic_phase.md)中已经核验。这里不另证明任意周期解都存在这样的邻域相位；若没有横向稳定性等条件，不能从轨迹周期性直接推出它。

**定理 30.1（归一化的相位伴随方程）。** $Z$ 是 $T$ 周期解并满足
$$
 \dot Z=-A(t)^{\mathsf T}Z,\qquad Z(t)^{\mathsf T}F(\gamma(t))=\Omega.
\tag{30.1}
$$
若变分方程 $\dot v=A(t)v$ 的单周期矩阵 $M$ 的特征值 $1$ 为代数单重，则 (30.1) 与周期条件至多允许一份 $Z$；这份归一化周期解只靠线性化矩阵及周期轨迹即可确定。

**证明。** 对邻域关系 $\nabla\Theta(x)^{\mathsf T}F(x)=\Omega$ 关于 $x$ 求导，得 $D^2\Theta\,F+DF^{\mathsf T}\nabla\Theta=0$。沿 $\gamma$，第一项是 $\dot Z$，得到微分式；归一化来自原关系，周期性来自动力轨迹周期与梯度单值性。设 $\Phi(t)$ 为变分基本解，$\Phi(0)=I$，则伴随解是 $\Phi(t)^{-\mathsf T}Z(0)$；它周期恰当 $M^{\mathsf T}Z(0)=Z(0)$。右零空间 $\ker(M-I)$ 含切向量 $F(\gamma(0))\ne0$。代数单重令左固定向量一维。若其与切向量配对为零，切向量落在 $(\ker(M^{\mathsf T}-I))^\perp=\operatorname{im}(M-I)$，于是存在广义特征向量，矛盾。故条件 $Z(0)^{\mathsf T}F(\gamma(0))=\Omega$ 唯一选定比例；沿流配对守恒，任一时刻都保持该归一化。

若改用“相位单位为时间”，相位速度可归一成 $1$，所得伴随解便整体除以 $\Omega$。不先说明归一化，就不能把两套相位响应曲线的数值直接拿来比较。

## 30.2　瞬时推一下，和持续推一会儿是两个量

在时刻 $t$ 从 $\gamma(t)$ 瞬间改至 $\gamma(t)+\varepsilon b$，然后按原方程演化。Taylor 公式直接给
$$
 \Delta\Theta=\varepsilon Z(t)^{\mathsf T}b+O(\varepsilon^2).
\tag{30.2}
$$
取 $b$ 与相位梯度正交，线性项为零，仍可能有二阶偏移。若扰动最初从圈上开始且不瞬移，而是在一个固定时间窗内满足 $\dot x_\varepsilon=F(x_\varepsilon)+\varepsilon h(t)$，则影响要沿着整段轨迹积分。

**命题 30.2（固定时间窗的相位输入）。** 设 $h$ 在 $[0,H]$ 上连续有界，$H$ 固定，$x_\varepsilon(0)=\gamma(0)$。小 $\varepsilon$ 下选同一连续相位分支，则
$$
 \Theta(x_\varepsilon(H))-\Theta(\gamma(0))-\Omega H
 =\varepsilon\int_0^H Z(t)^{\mathsf T}h(t)\,dt+O(\varepsilon^2).
\tag{30.3}
$$

**证明。** 在周期轨迹的紧邻域内取 $F$ 的局部 Lipschitz 界；固定窗用 Grönwall 估计 $x_\varepsilon(t)-\gamma(t)=O(\varepsilon)$ 一致成立，且参数足够小时轨迹留在这邻域。沿扰动轨迹做链式法则，
$$
 \frac{d}{dt}\Theta(x_\varepsilon(t))=\Omega+
           \varepsilon\nabla\Theta(x_\varepsilon(t))^{\mathsf T}h(t).
$$
梯度在此邻域 Lipschitz，因而积分中的梯度换成 $Z(t)$ 只差 $O(\varepsilon)$；前面再乘 $\varepsilon$ 即得余项。相位沿连续分支积分，避免把跨过 $2\pi$ 当作突然倒走。这个估计的常数可以依赖 $H$，所以不能直接设 $H=1/\varepsilon$ 再宣称误差仍同阶。

## 30.3　用显式等时线核对公式与方向

在 Stuart–Landau 例里，取圈上正交极基 $e_r=(\cos\theta,\sin\theta)$、$e_\theta=(-\sin\theta,\cos\theta)$。由 (29.3) 得
$$
 Z(\theta)=\frac{e_\theta-\beta e_r}{r_*}.
\tag{30.4}
$$
它与切向速度 $\Omega r_* e_\theta$ 的配对为 $\Omega$，与单位径向的配对为 $-\beta/r_*$，恰复核上章的径向偏移。当 $\beta=0$ 时没有径向一阶相位响应，但沿切向照样有。

若以圈上几何角 $\theta(t)=\theta_0+\Omega t$ 起步，取 $h(t)=\cos(\Omega t+\psi)e_x$，对一整周应用 (30.3) 的积分，得到
$$
 -\frac{T}{2r_*}\bigl(\sin(\theta_0-\psi)+\beta\cos(\theta_0-\psi)\bigr).
\tag{30.5}
$$
这是相位偏移除以 $\varepsilon$ 的一阶系数。计算中 $Z\cdot e_x=(-\sin\theta-\beta\cos\theta)/r_*$，同频乘积的双频项一周平均为零，剩下 $\theta_0-\psi$ 的正弦与余弦。即便输入的整周期平均为零，也可能和周期变化的敏感方向对齐，产生非零的相位响应。

## 习题

<div data-mb-exercise="ch30-ex01">

**习题 30.1。** 在 (30.4) 取 $r_*=2,\beta=1,\theta=0$。求 $Z$ 的笛卡尔坐标，并比较水平向右、竖直向上两个等强小推移的一阶相位效果。

</div>

<div data-mb-exercise="ch30-ex02">

**习题 30.2。** 由 $F=f(r)e_r+r g(r)e_\theta$ 写出 (29.1) 在圈上 $DF$ 对单位径向、切向两个向量的作用。直接用它核对 (30.4) 满足第一条伴随微分关系。

</div>

<div data-mb-exercise="ch30-ex03">

**习题 30.3。** 设某周期轨迹的单周期矩阵 $M=\begin{pmatrix}1/2&0\\-1/4&1\end{pmatrix}$，起点处 $F(\gamma(0))=2e_2$，且 $\Omega=1$。解出归一化左固定向量 $Z(0)$。

</div>

<div data-mb-exercise="ch30-ex04">

**习题 30.4。** 对式 (30.5) 分别取 $\theta_0-\psi=0,\pi/2$，求整周的一阶系数。若 $\beta=0$，哪一种输入相位仍给非零响应？

</div>

<div data-mb-exercise="ch30-ex05">

**习题 30.5。** 在 Stuart–Landau 圈上由 $\theta_0=0$ 出发，取恒定水平输入 $h=e_x$。求整周和前半周的相位响应一阶系数。整周一阶为零能说明精确响应也为零吗？

</div>

[解答见本册习题解答](SOLUTIONS.md#第三十章)。
