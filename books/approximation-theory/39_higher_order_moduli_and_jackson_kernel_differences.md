# 第三十九章　高阶差分模量与 Jackson 核中的多项抵消

第五章通过集中在零点附近的正三角核证明了一阶连续模量的 Jackson 逼近界。若函数已经具有数阶光滑性，仅仅继续使用一阶连续模量会丢失更快的逼近速度。例如非恒定的光滑函数的一阶差分通常只是关于步长一阶小。要获得对应于更高正则性的误差，需要让近似误差直接成为高阶差分的平均，而不是一阶差分的平均。本章用一份正三角核和明确的二项式抵消构造高阶 Jackson 逼近。

## 39.1 周期函数的高阶连续模量

在圆周上把函数视为连续的 $2\pi$ 周期函数，范数为 $\|f\|_\infty$。用平移算子 $\tau_h f(x)=f(x+h)$ 定义
$$
 \Delta_h^r f=(\tau_h-I)^r f
 =\sum_{j=0}^r(-1)^{r-j}\binom rj f(x+jh),
$$
其中整数 $r\ge1$。定义 $r$ 阶连续模量
$$
 \omega_r(f,t)_\infty=\sup_{|h|\le t}\|\Delta_h^r f\|_\infty .
$$
它随 $t>0$ 非减，且连续函数的一致连续性保证 $\omega_r(f,t)_\infty\to0$ 当 $t\downarrow0$。导数存在时，有前向差分的积分式
$$
 \Delta_h^r f(x)=
 \int_0^h\cdots\int_0^h f^{(r)}(x+s_1+\cdots+s_r)\,ds_1\cdots ds_r,
$$
先对 $r=1$ 使用基本定理，然后逐次作差。于是 $\omega_r(f,t)_\infty\le t^r\|f^{(r)}\|_\infty$。

**引理 39.1（高阶模量的尺度增长）**　对所有 $h,t$（$t>0$），
$$
 \|\Delta_h^r f\|_\infty
 \le (1+|h|/t)^r\omega_r(f,t)_\infty.
$$

**证明。** 若 $h=0$ 结论显然。令 $q=\lceil |h|/t\rceil\ge1,\ \eta=h/q$，则
$$
 \tau_h-I=(\tau_\eta-I)
               (I+\tau_\eta+\cdots+\tau_\eta^{q-1}).
$$
两个因子交换，所以取 $r$ 次幂后，利用平移的范数为一，得到
$$
 \|\Delta_h^r f\|_\infty
 \le q^r\|\Delta_\eta^r f\|_\infty
 \le q^r\omega_r(f,t)_\infty.
$$
由于 $q\le1+|h|/t$，得结论。证毕。

这个估计指出在采用集中核平均时，即使核有非零的远端尾部，只要它有足够高的矩，就能控制任意大平移上的高阶差分。

## 39.2 集中核的高阶矩估计

取整数 $m\ge2$ 及正整数 $s$，定义非负三角多项式
$$
 K_{m,s}(t)=c_{m,s}\left(\frac{\sin(mt/2)}{\sin(t/2)}\right)^{2s},
 \qquad
 \int_{-\pi}^{\pi}K_{m,s}(t)\,dt=1.
$$
在零点用连续延拓，归一化常数 $c_{m,s}>0$。因为
$$
 \left(\frac{\sin(mt/2)}{\sin(t/2)}\right)^2
 =\left|\sum_{j=0}^{m-1}e^{ijt}\right|^2,
$$
右侧为次数 $m-1$ 的非负三角多项式；取 $s$ 次幂后，$K_{m,s}$ 的次数至多为 $s(m-1)$。

**命题 39.2（集中核的矩）**　对 $|t|\le\pi$，存在只依赖 $s$ 的常数 $C_s$ 使
$$
 K_{m,s}(t)\le C_s m(1+m|t|)^{-2s}.
$$
特别当 $2s>r+1$ 时，
$$
 \int_{-\pi}^{\pi}K_{m,s}(t)(1+m|t|)^r\,dt\le C_{r,s}.
$$

**证明。** 由几何和表达式，比值的模至多为 $m$；又因 $|\sin(t/2)|\ge |t|/\pi$，它也至多为 $\pi/|t|$。当 $|t|\le1/m$ 时，利用 $\sin u\ge2u/\pi$ 于 $[0,\pi/2]$ 和 $\sin u\le u$ 于正轴，得比值的模至少 $2m/\pi$。所以未归一化核的积分至少为
$$
 \frac2m(2m/\pi)^{2s},
$$
归一化常数至多为一个依赖 $s$ 的常数乘 $m^{1-2s}$。再将比值的两个上界合并，得所需点态估计。乘以 $(1+m|t|)^r$ 积分并作换元 $v=m|t|$，得到上界为常数乘
$$
 \int_0^\infty(1+v)^{r-2s}\,dv .
$$
条件 $r-2s<-1$ 保证其有限，且与 $m$ 无关。证毕。

## 39.3 让误差恰成为高阶差分

记 $\mathcal T_n$ 为次数不超过 $n$ 的三角多项式空间。构造
$$
 J_{m,r} f(x)=\int_{-\pi}^{\pi}K_{m,s}(t)
   \sum_{j=1}^r(-1)^{j+1}\binom rj f(x+jt)\,dt,
$$
其中固定 $s$ 满足 $2s>r+1$。

**命题 39.3（逼近算子的次数）**　$J_{m,r}f\in\mathcal T_{s(m-1)}$。

**证明。** 对每个整数 $k$，记 Fourier 系数为 $\widehat f(k)=(2\pi)^{-1}\int_{-\pi}^{\pi} f(x)e^{-ikx}\,dx$。由连续性和有限区间积分的 Fubini 定理，单项平移平均的系数为
$$
 \widehat f(k)\int_{-\pi}^{\pi}K_{m,s}(t)e^{ikjt}\,dt.
$$
当 $|k|>s(m-1)$ 且 $j\ge1$ 时，有 $|kj|>s(m-1)$，因为核是次数至多 $s(m-1)$ 的三角多项式，最后积分为零。所有有限项相加，得到 $J_{m,r}f$ 在频带外系数为零。该函数连续，因此由 Fejér 均值的一致逼近（第五章所用的周期函数基础），它等于剩余有限 Fourier 和，故属于指定三角多项式空间。证毕。

令最优一致逼近误差
$$
 E_n(f)_\infty=\inf_{P\in\mathcal T_n}\|f-P\|_\infty.
$$

**定理 39.4（高阶 Jackson 直接定理）**　对 $r\ge1$ 与任意连续周期函数 $f$，存在仅依赖 $r$ 的常数 $C_r$，使对每个 $n\ge1$，
$$
 E_n(f)_\infty\le C_r\,\omega_r(f,1/n)_\infty.
$$

**证明。** 首先从二项式定义与核归一化可直接核对
$$
 f(x)-J_{m,r}f(x)
 =(-1)^r\int_{-\pi}^\pi K_{m,s}(t)\Delta_t^r f(x)\,dt.
$$
所以由引理 39.1 和命题 39.2，
$$
 \begin{aligned}
 \|f-J_{m,r}f\|_\infty
 &\le\omega_r(f,1/m)_\infty
    \int_{-\pi}^\pi K_{m,s}(t)(1+m|t|)^r\,dt\\
 &\le C_{r,s}\omega_r(f,1/m)_\infty .
 \end{aligned}
$$
按命题 39.3，该近似多项式的次数至多为 $s(m-1)$。若 $n\ge s$，取 $m=\lfloor n/s\rfloor+1$，则次数不超过 $n$，且 $n/m\le s$，由引理 39.1 把 $\omega_r(f,1/m)_\infty$ 控制为常数倍 $\omega_r(f,1/n)_\infty$。若 $1\le n<s$，可直接取常数近似：下一段说明 $E_0(f)_\infty\le C_{r,s}\omega_r(f,1/n)_\infty$，所以同样成立。

补充这个常数近似。将 $(-1)^r\Delta_t^r f(x)$ 对 $t$ 用均匀概率测度 $dt/(2\pi)$ 平均，除 $f(x)$ 项外，每个 $f(x+jt)$ 的平均都是常数 $\overline f$（$j$ 为正整数，平移绕圆周整数次）。二项式和给出平均等于 $f(x)-\overline f$。故
$$
 \|f-\overline f\|_\infty
 \le(1+\pi n)^r\omega_r(f,1/n)_\infty .
$$
当 $n<s$ 时系数有固定上界。选 $s$ 仅依赖 $r$，整个常数就仅依赖 $r$。证毕。

定理中的构造算子没有逐点正性保证，因为它包含有不同符号的系数；其基础核为正是为了控制平均误差，而不是为了让最终的近似算子保持所有形状性质。

## 习题

<div data-mb-exercise="ch39-ex01">

**39.1** 对 $f(x)=e^{ikx}$ 计算高阶连续模量 $\omega_r(f,t)_\infty$，其中 $k$ 为非零整数。

</div>

<div data-mb-exercise="ch39-ex02">

**39.2** 证明对 $c>0$，有 $\omega_r(f,ct)_\infty\le \max(1,\lceil c\rceil)^r\omega_r(f,t)_\infty$。

</div>

<div data-mb-exercise="ch39-ex03">

**39.3** 对 $m=s=2$，将归一化核 $K_{2,2}$ 写成常数项和两个余弦项的形式。

</div>

<div data-mb-exercise="ch39-ex04">

**39.4** 当 $r=2$ 时，写出 $J_{m,2}$ 的具体表达式并核对误差恰为 $\Delta_t^2 f$ 的核平均。

</div>

<div data-mb-exercise="ch39-ex05">

**39.5** 证明实函数 $\cos((n+1)x)$ 的 $n$ 次三角多项式最佳一致误差恰为一。提示：用峰谷处的交替符号和三角多项式的零点个数。

</div>

[本章习题解答](SOLUTIONS.md#第三十九章)
