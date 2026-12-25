# 第三十七章　匀速角变量上求一个原函数，为什么有时会被小除数阻挡

第八章引入作用量–角坐标，把可积 Hamilton 系统的运动写成环面上的匀速转动。研究微小扰动时，常需要把角变量中平均为零的项写成沿未扰动转动的导数。一个角变量里的周期原函数只需零均值；多个角变量中的原函数却要除以频率的整数线性组合。即使每个这样的组合都非零，如果它们趋零太快，仍可能不存在正则原函数。本章精确描述这一线性问题的可解性和小除数损失。

## 37.1 环面上的沿流求导

设 $d\ge1$，角变量 $\theta\in\mathbb T^d=(\mathbb R/2\pi\mathbb Z)^d$，统一使用归一化测度 $(2\pi)^{-d}d^d\theta$。给定固定频率向量 $\omega\in\mathbb R^d$，定义
$$
 D_\omega u=\sum_{j=1}^d\omega_j\partial_{\theta_j}u.
$$
对连续可微周期函数，链式法则给
$\frac d{dt}u(\theta+t\omega)=D_\omega u(\theta+t\omega)$。
考虑方程
$$
 D_\omega u=f.
 \tag{37.1}
$$

写 Fourier 展开 $u=\sum_{k\in\mathbb Z^d}u_k e^{ik\cdot\theta}$，$f$ 同样展开。对光滑函数分部积分可得系数关系，若在分布意义下处理导数关系也相同：
$$
 i(k\cdot\omega)u_k=f_k.
 \tag{37.2}
$$
定义共振集合 $\mathcal R_\omega=\{k\in\mathbb Z^d:k\cdot\omega=0\}$，它总含 $k=0$。

**命题 37.1（共振相容性与有限模态原函数）。** 若 (37.1) 有分布解，则 $f_k=0$ 对所有 $k\in\mathcal R_\omega$ 成立。当 $f$ 是有限三角多项式且满足上述相容条件时，有有限三角多项式解，取
$u_k=f_k/(i k\cdot\omega)$（非共振），$u_k=0$（共振）。若 $f$ 实值，此选择也实值。对任意两个分布解，它们之差仅允许具有共振 Fourier 系数。

**证明。** 必要性和最后一断言由 (37.2)。对有限 Fourier 支撑，上述系数定义可直接核对 (37.1)；实值性来自 $f_{-k}=\bar f_k$，且 $i(-k\cdot\omega)=\overline{i(k\cdot\omega)}$。证毕。

例如 $\omega=(1,1)$ 的共振模式包含 $k=(j,-j)$。函数 $\cos(\theta_1-\theta_2)$ 虽然角平均为零，却沿所有匀速轨迹不变，因此一般没有周期原函数；而 $\cos(\theta_1+\theta_2)$ 可写成 $D_\omega(\sin(\theta_1+\theta_2)/2)$。两者的区别不是系数大小，而在于与频率向量的整数关系。

## 37.2 当除数有幂律下界时，原函数损失多少正则性

设 $\omega$ 非共振，即 $k\cdot\omega\ne0$ 对所有 $k\in\mathbb Z^d\setminus\{0\}$。用 Euclidean 长度 $|k|$，假设存在 $\gamma>0,\tau\ge0$ 满足 Diophantine 条件
$$
 |k\cdot\omega|\ge\gamma |k|^{-\tau}\quad
       (k\in\mathbb Z^d\setminus\{0\}).
 \tag{37.3}
$$
这不仅要求非零，还对所有整数模态给出统一的幂律下界。定义谱 Sobolev 范数
$\|u\|_{H^s}^2=\sum_k (1+|k|^2)^s|u_k|^2$，
其中 $s$ 可为任意实数。

**定理 37.2（小除数的 Sobolev 界）。** 若 $\omega$ 满足 (37.3)，且 $f\in H^s(\mathbb T^d)$、$f_0=0$，则 (37.1) 存在唯一零平均的 $H^{s-\tau}$ 解，且
$$
 \|u\|_{H^{s-\tau}}\le\gamma^{-1}\|f\|_{H^s}.
 \tag{37.4}
$$
若 $f$ 光滑，则解也光滑；若还求有界连续的一阶导数，只需取 $s-\tau>d/2+1$。

**证明。** 定义 $u_0=0$，非零模态用 (37.2) 求系数。由 (37.3)，
$(1+|k|^2)^{s-\tau}|u_k|^2
 \le\gamma^{-2}(1+|k|^2)^s|f_k|^2$，
因为 $|k|^{2\tau}\le(1+|k|^2)^\tau$。求和即得 (37.4)，并保证该 Fourier 级数在所述 Sobolev 空间中定义了分布，方程由每个系数恒等式成立。唯一性来自非零模态无共振，零平均由定义保证。光滑 $f$ 的 Fourier 系数在任意幂加权二和中可积，故解的任意 Sobolev 范数也有限。对一阶导数，由 Cauchy 不等式，
$$
 \sum_k |k|\,|u_k|
 \le \|u\|_{H^{s-\tau}}
       \left(\sum_k |k|^2(1+|k|^2)^{-(s-\tau)}\right)^{1/2}.
$$
后一个和在 $s-\tau>d/2+1$ 时有限（按整数格点半径分壳），因此一阶导数级数绝对一致收敛，也给同样方式控制原函数本身；任意高阶导数的结论同理。证毕。

若已知 $f$ 的 Fourier 系数绝对值按指数衰减，例如 $\lvert f_k\rvert\le M e^{-\sigma |k|}$，$\sigma>0$，则任意 $0<\sigma'<\sigma$ 下
$$
 |u_k|\le \frac M\gamma\left(\sup_{r\ge1}r^\tau e^{-(\sigma-\sigma')r}\right)
             e^{-\sigma' |k|}.
 \tag{37.5}
$$
括号有限。这种形式表达解析性估计中常有的“牺牲一点指数宽度，换取小除数的多项式控制”，而不是把所有非共振频率视为同样稳定。

## 37.3 非共振还不足以保证光滑原函数

**命题 37.3（Liouville 小除数反例）。** 存在无整数共振的 $\omega\in\mathbb R^2$ 和实值、零平均、光滑的 $f$，使 (37.1) 不存在任何周期分布解。

**证明。** 取 Liouville 型无理数 $\alpha=\sum_{l\ge1}10^{-l!}$，令 $\omega=(1,\alpha)$。截断到第 $j$ 项可写为 $p_j/q_j$，$q_j=10^{j!}$（不要求分数已经约分），且 $0<|\alpha-p_j/q_j|<2 q_j^{-(j+1)}$ 对充分大的 $j$ 成立。它是无理数：若 $\alpha=p/q$ 有理，由于截断严格小于 $\alpha$，差至少为 $1/(q q_j)$，这与上述上界对大 $j$ 矛盾。

取 $k_j=(-p_j,q_j)$。则 $|k_j|\asymp q_j$ 且 $0<|k_j\cdot\omega|=|q_j\alpha-p_j|<2q_j^{-j}$。只取充分大的 $j$，定义实函数
$$
 f(\theta)=\sum_j q_j^{-j/2}\cos(k_j\cdot\theta).
$$
对任意固定微分阶 $s$，项的绝对导数界不超过常数乘 $q_j^{s-j/2}$；随 $j$ 增大指数趋负，且 $q_j$ 增长很快，所以该界可和。逐阶一致收敛给 $f\in C^\infty$，均值零；$k_j$ 彼此不同且不互为负号，因此 Fourier 系数在 $k_j$ 处为 $q_j^{-j/2}/2$。任何分布解的相应系数必须由 (37.2) 给出，绝对值至少 $q_j^{j/2}/4$，随 $|k_j|\asymp q_j$ 增长超过任意固定幂次。但紧环面上的分布 Fourier 系数最多按固定幂次增长：分布在光滑测试函数空间的连续性给某个有限阶导数半范数的界，将测试函数取为单个指数便得。这是矛盾。证毕。

无整数共振仅仅保证每个非零模态的形式系数可计算，不能保证全部系数对应有意义的分布。下一章在明确排除小除数的有限阶 Hamilton 扰动中应用这一线性方程，说明正则平均成功的范围，以及共振项为何必须保留。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对 $\omega=(1,2)$，判断 $\cos(2\theta_1-\theta_2)$、$\sin(\theta_1+\theta_2)$ 是否满足 (37.1) 的相容性；对相容者求一个零平均原函数。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 对 $d=1,\omega\ne0$，证明任何零平均连续 $f$ 都存在周期可微原函数，并直接核对 (37.4) 可以取 $\tau=0$、$\gamma=|\omega|$。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 设 $\omega\in\mathbb R^d$ 满足 (37.3)，$f$ 的 Fourier 支撑在 $0<|k|\le K$。证明 $\|u\|_2\le K^\tau\gamma^{-1}\|f\|_2$，以及 $\|\nabla_\theta u\|_2\le K^{\tau+1}\gamma^{-1}\|f\|_2$。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 对 $\omega=(1,\sqrt2)$，证明存在绝对常数 $\gamma>0$ 使 $|k\cdot\omega|\ge\gamma/|k|$ 对所有非零整数向量 $k$ 成立。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 假定存在一序列不同的整数模态 $k_j$，使 $|k_j\cdot\omega|\le |k_j|^{-j}$、$|k_j|\ge2^j$，且不互为相反数。构造一个光滑实值 $f$，证明 (37.1) 无分布解（允许 $\omega$ 还有其他共振）。

</div>
