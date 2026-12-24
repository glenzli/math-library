# 第四十三章　分拆总和的局部极限：从 Fourier 反演找回完整的 Hardy–Ramanujan 常数

普通中心极限定理只数一个宽窗里有多少概率，无法回答一个精确整数占多少。分拆数的乘法常数需要的正是这份局部信息。把几何重数的特征函数相乘以后，零频率附近仍是熟悉的高斯；困难在于能否把其余频率都忽略。不同大小的部件带有不同相位，单个因子有时会恰逢周期，很多连续大小一起看却不能一起躲开。沿这个思路可以得到格点局部极限，再与 Euler 乘积的前因子拼合，得到完整的首项渐近式。

## 43.1 中央频率的二阶近似

沿用[几何占位](40_integer_partition_boltzmann_geometric_occupancies.md)的总和 $S$，令 $q=\mathrm e^{-t}$、$\phi_t(u)=\mathbb E_t\mathrm e^{iuS}$。把独立几何变量的特征函数相乘，得

$$
 \phi_t(u)=\prod_{j\ge1}\frac{1-q^j}{1-q^j\mathrm e^{i j u}}
   =\exp\!\left(\sum_{j,k\ge1}\frac{\mathrm e^{-tjk}}{k}
                     \bigl(\mathrm e^{i jku}-1\bigr)\right).
$$

第二式由对数的幂级数给出，级数绝对收敛；它也明确选定了指数中的连续对数，不必在不同频率重新选支。将指数展开，

$$
 \phi_t(u)\mathrm e^{-i\mu(t)u}
 =\exp\!\bigl(-\tfrac12v(t)u^2+O(|u|^3t^{-4})\bigr).
$$

一、二阶系数分别为 $\mu(t)=\sum_{j,k}j\mathrm e^{-tjk}$、$v(t)=\sum_{j,k}j^2k\mathrm e^{-tjk}$。余项由三阶绝对和 $\sum_{j,k}j^3k^2\mathrm e^{-tjk}$ 控制；对 $h>0$ 有 $\sum_j j^3\mathrm e^{-hj}\le C h^{-4}$（几何级数三次求导，在 $h\le1$ 时用 $1-\mathrm e^{-h}\ge c h$，在 $h\ge1$ 时用指数衰减）。取 $h=tk$ 后外层只剩 $\sum k^{-2}$，故为 $O(t^{-4})$。于是对固定实数 $z$，取 $u=z t^{3/2}$，用 $v(t)\sim2A/t^3$ 得中央极限 $\phi_t(u)\mathrm e^{-i\mu(t)u}\to\mathrm e^{-Az^2}$。

## 43.2 一段连续的部件大小挡住远频率

从因子绝对值可读出

$$
 |\phi_t(u)|=\prod_{j\ge1}
 \left(1+\frac{2q^j(1-\cos(ju))}{(1-q^j)^2}\right)^{-1/2}.
$$

只保留 $J_t=\{j:1/t\le j\le2/t\}$ 这批因子就足以估计。对这些 $j$，$q^j$ 在固定的 $[\mathrm e^{-2},\mathrm e^{-1}]$ 内，所以取对数后有 $|\phi_t(u)|\le\exp(-c\sum_{j\in J_t}(1-\cos(ju)))$，其中 $c>0$ 与 $t,u$ 无关。把 $|u|\le\pi$ 分成三段：

- 当 $|u|\le c_0t$，取小的固定 $c_0$，则所有 $|ju|\le2c_0$，有 $1-\cos(ju)\ge c_1(ju)^2$。因 $\sum_{j\in J_t} j^2$ 至少是常数乘 $t^{-3}$，得 $|\phi_t(u)|\le\exp(-c_2u^2/t^3)$，可给中央积分作可积支配。
- 当 $c_0t\le |u|\le Kt$（$K$ 固定且大），令 $a=|u|/t\in[c_0,K]$。$t\sum_{j\in J_t}(1-\cos(a jt))$ 一致近似 $\int_1^2(1-\cos(a y))\,dy$，因为被积函数对 $y$ 的导数一致有界。这个连续积分在指定紧区间中有正最小值，所以绝对值为 $O(\exp(-c_3/t))$。
- 当 $Kt\le |u|\le\pi$，连续整数的几何和满足 $|\sum_{j\in J_t}\mathrm e^{iju}|\le1/|\sin(u/2)|\le\pi/|u|$。取 $K>4\pi$，则这一界不足 $|J_t|$ 的一半（$t$ 充分小时），故 $\sum_{j\in J_t}(1-\cos(ju))$ 至少是常数乘 $1/t$，仍有指数小界。

三段分别利用了小角展开、紧区间的非零振荡、以及长连续整数段的相位抵消。这比只说「除零频率外有抵消」更强，因为它控制了频率随 $t$ 移动时的所有中间区间。

## 43.3 局部极限和完整首项

**定理（格点局部极限）。** 若整数 $m=m_t$ 满足 $(m-\mu(t))t^{3/2}\to z_0$，则

$$
 t^{-3/2}\Pr_t(S=m)\longrightarrow
      \frac{1}{2\sqrt{\pi A}}\exp(-z_0^2/(4A)).
$$

**证明。** Fourier 反演给 $\Pr_t(S=m)=(2\pi)^{-1}\int_{-\pi}^{\pi}\phi_t(u)\mathrm e^{-imu}\,du$。对 $|u|>c_0t$，上一节的指数界在除以 $t^{3/2}$ 后仍趋零。其余部分换元 $u=z t^{3/2}$，积分区间扩张到全实轴；被积函数逐点趋于 $\mathrm e^{-Az^2-i z_0z}$，且绝对值被 $\mathrm e^{-c_2 z^2}$ 支配。应用支配收敛并算标准高斯 Fourier 积分，就得所述常数。

**推论（Hardy–Ramanujan 首项）。** 普通整数分拆数满足

$$
 p(n)\sim \frac{1}{4\sqrt3\,n}
                \exp\!\left(\pi\sqrt{\frac{2n}{3}}\right).
$$

**证明。** 令 $t=\sqrt{A/n}$。由[均值次阶式](42_euler_partition_product_singular_trapezoid_prefactor.md)，$(n-\mu(t))t^{3/2}\to0$，故 $\Pr_t(S=n)\sim t^{3/2}/(2\sqrt{\pi A})$。又

$$
 p(n)=\Pr_t(S=n)\,Z(t)\,\mathrm e^{tn}
 \sim \frac{t^2}{2\pi\sqrt{2A}}\exp(A/t+tn).
$$

将 $A=\pi^2/6$ 和 $t^2=A/n$ 代入即得。于是指数主项来自倾斜量，$n^{-1}$ 的因子来自乘积前因子与格点概率相乘，两者缺一不可。

## 习题

<div data-mb-exercise="ch43-ex01">

从 $\sum_{k\ge1} z^k/k=-\log(1-z)$ 写出特征函数的指数表示。指出为何将 $u$ 的二次项抽出后，三阶余项需要 $\sum_{j,k}j^3k^2\mathrm e^{-tjk}$ 而不是 $\sum_{j,k}j^3k^3\mathrm e^{-tjk}$。

</div>

<div data-mb-exercise="ch43-ex02">

对任意 $N$ 个连续整数，从几何和公式证明其相位和的绝对值至多 $1/|\sin(u/2)|$（$0<|u|\le\pi$），并用它核对远频率段的衰减。

</div>

<div data-mb-exercise="ch43-ex03">

把 $t=\sqrt{A/n}$ 代入三因子 $\Pr_t(S=n)$、$Z(t)$、$\mathrm e^{tn}$ 的主项，逐项化简并核对 $1/(4\sqrt3\,n)$。

</div>

<div data-mb-exercise="ch43-ex04">

在 $t=\sqrt{A/n}$ 下，令 $m=n+\lfloor y t^{-3/2}\rfloor$（固定实数 $y$）。求 $\Pr_t(S=m)/\Pr_t(S=n)$ 的极限。

</div>

<div data-mb-exercise="ch43-ex05">

从完整首项渐近式推出，对固定 $c\ge0$，均匀的 $n$ 分拆中大小一的部件数 $X_1$ 满足 $\Pr(X_1\ge\lceil c\sqrt n\rceil)\to\exp(-c\sqrt A)$。

</div>
