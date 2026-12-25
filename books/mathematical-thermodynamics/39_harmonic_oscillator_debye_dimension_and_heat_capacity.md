# 第三十九章　为什么谐振子各自难以被激发，一块低温晶体的热容却能呈现幂律

有限离散能级的热容在低温时往往极小（第三十七章）。但一种连续的振动谱可以包含任意小的正频率，温度下降时总有一些低频模态被激发。Debye 模型将这个差别表达成一个积分。我们从单个量子谐振子的能级求出热容，再把频率分布中的幂次与温度幂次联系起来。本章使用固定结构的非相互作用振动模态，不包含热膨胀或非谐相互作用。

## 39.1 单个模态的热容权重

采用能量单位使 $k_B=\hbar=1$，频率参数 $\omega>0$ 因而是能级间隔，温度 $T>0$ 以能量计。量子谐振子的能级为 $\omega(j+1/2)$，$j=0,1,\ldots$。由几何级数，
$$
 Z_\omega(T)=\frac{\exp(-\omega/(2T))}{1-\exp(-\omega/T)},\qquad
 U_\omega(T)=\frac\omega2+\frac{\omega}{\exp(\omega/T)-1}.
 \tag{39.1}
$$

内能也可由 $-\partial_\beta\log Z$（$\beta=1/T$）求得，或直接对几何概率分布计算期望。零点能量 $\omega/2$ 与 $T$ 无关，不贡献热容。定义通用的无量纲权重

$$
 \mathcal C(x)=\frac{x^2\exp(x)}{(\exp(x)-1)^2}
              =\left(\frac{x}{2\sinh(x/2)}\right)^2,\quad x>0,
 \qquad\mathcal C(0)=1.
 \tag{39.2}
$$

**命题 39.1（温度依赖）。** 固定 $\omega>0$ 时，$C_\omega(T)=dU_\omega/dT=\mathcal C(\omega/T)$；$\mathcal C$ 在 $x>0$ 严格递减，且

$$
 \mathcal C(x)=1-\frac{x^2}{12}+\frac{x^4}{240}+O(x^6)
       \quad(x\to0),\qquad
 \mathcal C(x)\sim x^2\exp(-x)\quad(x\to+\infty).
 \tag{39.3}
$$

**证明。** 微分 (39.1) 得 (39.2)。对数导数为 $2/x-\coth(x/2)<0$；不等式源于 $y\cosh y-\sinh y>0$（$y>0$），其导数为 $y\sinh y>0$、在零处值为零。零附近 Taylor 展开 $\sinh(x/2)$ 并取倒数平方得小参数展开；大参数时写作 $x^2\exp(-x)(1-\exp(-x))^{-2}$ 即得渐近。证毕。

因而 $0<\mathcal C(x)\le1$。有限个独立振动模态的热容等于这些权重之和；如果最低正频率固定，低温热容的下降由最低正频率控制，而不是一个固定温度幂次。

## 39.2 连续频率分布改变低温极限

设 $d$ 为正整数。Debye 型近似不是将所有频率都取成某个平均值，而是假设在一个截断频率 $\Omega>0$ 以下，模态密度为

$$
 g_d(\omega)=G\omega^{d-1}\quad(0\le\omega\le\Omega),\qquad
 g_d(\omega)=0\quad(\omega>\Omega),
 \tag{39.4}
$$

其中 $G>0$。总模态数（或单位体积模态数）为 $M=G\Omega^d/d$；以下在同一归一化下定义积分热容 $C_d(T)=\int_0^\Omega g_d(\omega)\mathcal C(\omega/T)d\omega$。将 $x=\omega/T$ 代入即得

$$
 C_d(T)=G T^d\int_0^{\Omega/T}x^{d-1}\mathcal C(x)\,dx .
 \tag{39.5}
$$

指数 $d-1$ 的物理动机是 $d$ 维波数空间中的线性色散：若 $\omega=c|k|$（$c>0$），波数的体积在 $|k|\le \omega/c$ 内与 $\omega^d$ 成比例，其关于频率的导数便与 $\omega^{d-1}$ 成比例。下一章将用一个精确周期晶格核对此近似的低温结论。

**定理 39.2（Debye 低温维数律）。** 在 (39.4) 的模型下，

$$
 \lim_{T\downarrow0}\frac{C_d(T)}{T^d}
 = G\Gamma(d+2)\zeta(d+1).
 \tag{39.6}
$$

**证明。** (39.2)-(39.3) 表明 $\int_0^\infty x^{d-1}\mathcal C(x)dx$ 有限，且截断上限 $\Omega/T\to\infty$。对 $x>0$，利用几何级数求导，
$$
 \frac{\exp(-x)}{(1-\exp(-x))^2}
 = \sum_{j\ge1}j\exp(-jx).
$$
全为非负项，故可由 Tonelli 定理交换积分与级数，得到
$$
 \begin{aligned}
 \int_0^\infty x^{d-1}\mathcal C(x)\,dx
 &=\sum_{j\ge1}j\int_0^\infty x^{d+1}\exp(-jx)\,dx\\
 &=\Gamma(d+2)\sum_{j\ge1}j^{-d-1}
  =\Gamma(d+2)\zeta(d+1).
 \end{aligned}
$$

其中 $\Gamma(d+2)=\int_0^\infty y^{d+1}\exp(-y)dy$，$\zeta(s)=\sum_{j\ge1}j^{-s}$（$s>1$）。$d\ge1$ 确保和式收敛，证明完成。

**例题 39.3（同一总模态数，三维和二维有不同律）。** 写 $G=dM/\Omega^d$。三维给 $C_3(T)\sim M(4\pi^4/5)(T/\Omega)^3$（利用 $\zeta(4)=\pi^4/90$）；二维给 $C_2(T)\sim12M\zeta(3)(T/\Omega)^2$。若三维模型有 $3N$ 个模态，则上述第一系数是常见的 $(12\pi^4/5)N$。三维立方律不是每个谐振子自身的低温展开，而是低频模态数随温度尺度的缩放。

## 39.3 高温极限和更一般的低频密度

对 $T\to\infty$，由 (39.3) 在 $0\le\omega/T\le\Omega/T$ 一致展开并积分，得到

$$
 \frac{C_d(T)}M
 =1-\frac{d}{12(d+2)}\left(\frac{\Omega}T\right)^2
   +\frac{d}{240(d+4)}\left(\frac{\Omega}T\right)^4
   +O((\Omega/T)^6).
 \tag{39.7}
$$

所以高温趋向总模态数 $M$；固定结构模型中每个模态最终贡献同一个无量纲热容。若恢复通常单位，单个模态的热容乘 $k_B$，而公式中的 $\omega/T$ 变为 $\hbar\omega/(k_BT)$（此处的 $\omega$ 对应通常角频率）。

**命题 39.4（幂律不依赖于整个密度的精确形状）。** 设非负可积密度 $g$ 支持于 $[0,\Omega]$，满足 $g(\omega)/\omega^{d-1}\to G>0$ 当 $\omega\downarrow0$。不要求远离零处的密度是幂函数。则
$\int_0^\Omega g(\omega)\mathcal C(\omega/T)d\omega$ 仍满足 (39.6) 的同一极限。

**证明。** 取固定而足够小的 $a\in(0,\Omega)$ 使对 $0<\omega<a$ 有 $g(\omega)\le2G\omega^{d-1}$。该段积分除以 $T^d$ 并作换元，得到被积函数 $\mathbf 1_{x<a/T}T^{1-d}g(Tx)\mathcal C(x)$；它逐点趋于 $Gx^{d-1}\mathcal C(x)$，并由 $2Gx^{d-1}\mathcal C(x)$ 支配。后者可积，应用支配收敛。余段 $[a,\Omega]$ 因 $\mathcal C$ 递减，其绝对值至多 $\mathcal C(a/T)\int_a^\Omega g$；(39.3) 表明它除以 $T^d$ 后趋零。证毕。

若密度只在严格正的频率间隙之后开始，低温时上述零频幂律假定就不成立；不能把三维几何本身当成获得立方律的全部条件。

## 习题

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 对两个固定独立的模态 $\omega$、$2\omega$（$\omega>0$），证明其总热容除以 $(\omega/T)^2\exp(-\omega/T)$ 在 $T\downarrow0$ 时趋于一；求高温极限。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 在一维 Debye 模型中求 $C_1(T)/T$ 的低温极限，用 $M,\Omega$ 表示，并写出归一化高温热容的二阶修正。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 令 $g(\omega)=G\omega^{d-1}+H\omega^{d+1}$ 在 $[0,\Omega]$ 上成立，$G,H>0$。证明低温热容的前两项为
$G\Gamma(d+2)\zeta(d+1)T^d+H\Gamma(d+4)\zeta(d+3)T^{d+2}+o(T^{d+2})$。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 假定 $d$ 维波数空间每单位实空间体积每个独立分支的模态密度为 $(2\pi)^{-d}$，且 $\omega=c|k|$。求低频密度的 $G$。若有两个线性分支，其速度参数分别为 $c_1,c_2>0$，求低温热容系数。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 设密度在 $[\omega_0,\omega_1]$ 上为常数 $G>0$，其余为零，$0<\omega_0<\omega_1$。证明当 $T\downarrow0$ 时其热容与 $G\omega_0^2T^{-1}\exp(-\omega_0/T)$ 等价。解释这和单个最低频率模态的指数前因子有何不同。

</div>
