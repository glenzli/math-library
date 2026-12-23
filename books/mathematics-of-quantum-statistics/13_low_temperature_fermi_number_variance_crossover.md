# 第十三章　温度趋零而窗口变长，哪一种方差先占上风

固定温度继续拉长窗口，最终会看到线性方差；先把温度降到零，再拉长窗口，只剩对数方差。这两个极限并不矛盾，但也没有告诉我们同时改变窗口和温度会看到什么。下面在一维格带上保留精确的热体积项，并用一个同时对低温和长窗口有效的公式，读出边界项究竟在哪里停止增长。

## 13.1 只有费米点附近提供热体积项

沿用上一章的模型，固定 $\mu\in(-2,2)$ 在带内部。两处费米点为 $-k_F,k_F$，其中 $k_F=\arccos(-\mu/2)\in(0,\pi)$，费米速度大小 $v_F=2\sin k_F>0$。由 $k$ 的均匀测度换到能量变量 $E=\varepsilon(k)$，在 $(-2,2)$ 的态密度为
$$
g(E)=\frac{1}{\pi\sqrt{4-E^2}},
$$
因为两支反函数各给一份 $1/|\varepsilon'(k)|$。这里是单位长度格点的无量纲能量密度。

**命题 13.1（热方差密度的低温首项）。** 当 $\beta\to\infty$，
$$
\chi_\beta=\frac{1}{\pi v_F\beta}+O_\mu(\beta^{-3}).
\tag{13.1}
$$

**证明。** 令 $f(u)=(1+e^u)^{-1}$。$f(u)(1-f(u))=-f'(u)$ 为偶函数，积分一，并且不超过 $e^{-|u|}$。先把
$$
\chi_\beta=\int_{-2}^2 g(E) f(\beta(E-\mu))(1-f(\beta(E-\mu)))\,dE
$$
分成 $|E-\mu|\le\delta$ 与其补集，其中 $\delta>0$ 足够小使第一段不碰带边。补集的积分不超过 $e^{-\beta\delta}\int g=e^{-\beta\delta}$。第一段代换 $u=\beta(E-\mu)$，用
$g(\mu+u/\beta)=g(\mu)+g'(\mu)u/\beta+O_\mu(u^2/\beta^2)$。奇的一次项在对称区间积分为零；二次误差有可积权 $u^2 e^{-|u|}$，连同换元因子给 $O_\mu(\beta^{-3})$。常数项将积分域延展到全线只损失指数小尾，得到 $g(\mu)/\beta$。因 $\sqrt{4-\mu^2}=2\sin k_F$，就是 (13.1)。

## 13.2 边界的对数只积到热长度

**定理 13.2（低温与窗口的统一方差）。** 对固定 $\mu\in(-2,2)$，同时对所有 $\ell\ge1,\beta\ge2$，
$$
V_\beta(\ell)=\ell\chi_\beta+
       \frac{\log\min(\ell,\beta)}{\pi^2}+O_\mu(1).
\tag{13.2}
$$
特别地，上一章的边界截距 $b_\beta=\pi^{-2}\log\beta+O_\mu(1)$。

**证明。** 零温占据为 $p_\infty(k)=\mathbf1_{\{\varepsilon(k)<\mu\}}$，其核在正指标 $r$ 为 $K_\infty(r)=\sin(k_Fr)/(\pi r)$。由
$$
|p_\beta(k)-p_\infty(k)|\le e^{-\beta|\varepsilon(k)-\mu|},
$$
并沿用 (13.1) 证明里的能量分段，有 $\int_{-\pi}^{\pi}e^{-\beta|\varepsilon(k)-\mu|}\,dk=O_\mu(\beta^{-1})$。所以对全部 $r$，
$$
|K_\beta(r)-K_\infty(r)|\le C_\mu/\beta.
$$
还需要具有距离衰减的两个界。由于 $p_\beta$ 在两半圈各单调且取值在 $[0,1]$，其总变化至多二。一次分部积分给 $|K_\beta(r)|\le C/r$。对二阶导数用链式法则，$f',f''$ 都以常数乘 $e^{-|u|}$ 为上界，色散的一、二阶导数有界，所以
$$
\|p_\beta''\|_{L^1}
 \le C(\beta^2+\beta)\int_{-\pi}^{\pi}e^{-\beta|\varepsilon(k)-\mu|}\,dk
 \le C_\mu\beta .
$$
再分部积分一次得 $|K_\beta(r)|\le C_\mu\beta/r^2$。

令 $m=\lfloor\beta\rfloor$。对 (12.1) 的边界和，在 $r>m$ 部分，用后一界及 $\min(r,\ell)\le r$，得它至多为 $C_\mu\beta^2\sum_{r>m}r^{-3}=O_\mu(1)$。在 $r\le m$，可用 $K_\infty$ 替代 $K_\beta$：平方差至多 $C_\mu/(\beta r)$，乘上权重至多 $r$ 后求和，误差同样 $O_\mu(1)$。所以边界和为
$$
\frac{2}{\pi^2}\sum_{r=1}^{m}\frac{\min(r,\ell)}{r^2}\sin^2(k_Fr)+O_\mu(1).
$$
若 $m>\ell$，其中 $r>\ell$ 的部分因 $\ell\sum_{r>\ell}r^{-2}\le1$ 只给有界项。对 $1\le r\le \min(m,\ell)$，分解 $2\sin^2(k_Fr)=1-\cos(2k_Fr)$。调和和给 $\log\min(m,\ell)+O(1)$，而余弦的部分和由公比 $e^{2ik_F}\ne1$ 的几何求和有界，分部求和使 $\sum\cos(2k_Fr)/r$ 一致有界。用 $\beta$ 代替 $m$ 只改变有界量，合起来就是 (13.2)。固定 $\beta$ 令 $\ell\to\infty$，再用 (12.3) 取出 $b_\beta$，由于余量在所有窗口上一致有界，得到截距的断言。

## 13.3 两个交叉尺度不能混为一谈

式 (13.2) 给出两件事。第一，边界的对数在窗口长过 $\beta$ 后停止随窗口增长，变成 $\log\beta$；这是核的热长度信息。第二，热体积项要从量级上追上边界，还需 $\ell/\beta$ 和 $\log\beta$ 一样大，所以是在 $\ell$ 约为 $\beta\log\beta$ 的尺度上比较。比如窗口刚到 $\ell\sim\beta$，体积项才是常数级，边界项仍随 $\log\beta$ 上升。对 $\ell$ 可能远大于 $\beta^3$ 的问题，(13.1) 的误差乘上 $\ell$ 不再可忽略，所以统一公式故意保留了精确的 $\ell\chi_\beta$。

带边的速度 $v_F=0$ 时，两条估计用的平滑态密度不在，不能把 $v_F=0$ 硬代进答案。下面的练习直接算带底，体积项已经有另一种低温幂次。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 取半填充 $\mu=0$，令 $\ell=\lfloor\beta^\gamma\rfloor$，其中 $\gamma>0$ 固定。比较 $0<\gamma\le1$ 与 $\gamma>1$ 两种方差的主项。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 固定带内 $\mu$ 和参数 $c>0$，令 $\ell=\lfloor c\beta\log\beta\rfloor$。求 $V_\beta(\ell)/\log\beta$ 的极限，并指出其中两份来源。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 改取化学势在带底 $\mu=-2$。用 $k=u/\sqrt\beta$ 证明 $\sqrt\beta\,\chi_\beta$ 趋于一个严格正的有限积分，写出此积分。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 半填充时 $k_F=\pi/2$。算 $\sum_{r=1}^m\sin^2(k_F r)/r$ 的常数项渐近；说明这一步为何还不能给 $b_\beta-\pi^{-2}\log\beta$ 的极限值。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 假定带内 $\mu$ 固定、$\beta\to\infty$ 且 $\ell\to\infty$，不规定二者的相对速度。用第八章的区域计数谱和有界独立变量的三角阵中心极限定理，证明中心化并除以其标准差的窗口计数趋于标准正态。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
