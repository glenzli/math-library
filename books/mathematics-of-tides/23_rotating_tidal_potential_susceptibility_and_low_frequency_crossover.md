# 第二十三章　潮势变得很慢，水位是否一定回到平衡潮形

在不旋转的封闭盆地里，越慢的势外力越容易让水位靠近平衡潮。旋转让另一条路变得可能：水可以用一股沿等高线的流速抵住一部分高度差，不必把全部外势都换成水位。只要有摩擦，这股平衡流又会渐渐衰减。低频响应因此要比较潮势的变化时长与这个慢支的摩擦时长。

## 23.1　梯度潮势的复振幅

沿用[第二十二章](22_rayleigh_damped_poincare_geostrophic_and_long_wave_roots.md)的周期矩形、等深 $H$、$c=\sqrt{gH}$、常 $f$ 和速度摩擦率 $\gamma>0$，在动量式右端加 $-\nabla\Phi$。$\Phi$ 的单位为每单位质量的能量，$-\Phi/g$ 对应平衡潮形的水位，空间常项不驱动任何速度。只考虑一个非零空间波数 $\mathbf k$，$K=|\mathbf k|$。取外势实场为 $\Phi_0 e^{i\mathbf k\cdot\mathbf x-i\omega t}$ 的实部，$\omega>0$，并写对应的复系数为 $E,U_\parallel,U_\perp$。令 $s=-i\omega$、$E_{\rm eq}=-\Phi_0/g$，从浅水方程得到
$$
 \begin{aligned}
    sE+iHKU_\parallel&=0,\\
    (s+\gamma)U_\parallel-fU_\perp&=-iK(gE+\Phi_0),\\
    (s+\gamma)U_\perp+fU_\parallel&=0 .
 \end{aligned}
 \tag{23.1}
$$
由定理22.1 的谱实部严格负，这个空间模态的周期解唯一，其他响应与它的差是衰减的齐次解。公式中的 $\omega$ 是正频率，$e^{-i\omega t}$ 的约定随后也决定传递函数虚部的符号。

**命题 23.1（旋转潮势传递函数）。** 对非零 $\Phi_0$，
$$
       E=\mathcal T_\gamma(\omega,K)E_{\rm eq},\qquad
       \mathcal T_\gamma(\omega,K)
          =\frac{c^2K^2(s+\gamma)}
            {s[(s+\gamma)^2+f^2]+c^2K^2(s+\gamma)} .
 \tag{23.2}
$$

**证明。** 因 $s+\gamma\ne0$，由第三式消去 $U_\perp$，再把第二式乘 $s+\gamma$：
$[(s+\gamma)^2+f^2]U_\parallel=-iK(s+\gamma)(gE+\Phi_0)$。结合第一式给
$p_{\gamma,K}(s) E=-HK^2(s+\gamma)\Phi_0$，其中 $p_{\gamma,K}$ 为 (22.4)。无纯虚根，所以能除以该式得到 (23.2)，速度仍通过 (23.1) 恢复。$\square$

## 23.2　低频和弱摩擦的极限不交换

设 $f\ne0$。对固定的 $\gamma>0$，令 $\omega\downarrow0$，(23.2) 的分子分母都趋 $c^2K^2\gamma$，所以 $\mathcal T_\gamma\to1$。但对固定 $\omega>0$ 且 $\omega\ne\Omega=\sqrt{f^2+c^2K^2}$，先令 $\gamma\downarrow0$，因 $s\ne0$ 可消去 $s$，得到 $c^2K^2/(\Omega^2-\omega^2)$；再取 $\omega\downarrow0$，得到
$$
                    \alpha=\frac{c^2K^2}{f^2+c^2K^2}\in(0,1).
 \tag{23.3}
$$
注意这两个取极限的步骤不同。固定摩擦、外势几乎不变时，流速会被摩擦逐渐消去，水位最终抵消势梯度。几乎无摩擦的时间谐波则保有零位涡约束，能让部分压力差由转向平衡而不变成水位差。可从 (22.3) 核对后者：潮势梯度没有旋度，$\gamma=0$ 时位涡守恒，而非零频谐波的位涡只能是零。

**定理 23.2（低频过渡尺度）。** 若 $\omega=\nu\gamma$，其中 $\nu\ge0$ 固定，令 $\gamma\downarrow0$，则
$$
                  \mathcal T_\gamma(\nu\gamma,K)
                      \longrightarrow
                  \alpha\frac{1-i\nu}{\alpha-i\nu}.
 \tag{23.4}
$$

**证明。** $s=-i\nu\gamma$，分母可写成
$\gamma[c^2K^2-i\nu\Omega^2]-i\nu\gamma^3(1-i\nu)^2$。分子为 $c^2K^2\gamma(1-i\nu)$。除以 $\gamma\Omega^2$ 后取极限，得到 (23.4)；目标分母因 $\alpha>0$ 不为零。$\square$

右边在 $\nu=0$ 为一、在 $\nu\to\infty$ 时趋向 $\alpha$。它的分母用 $\omega$ 表示，正与 (22.5) 的慢衰减尺度 $\alpha\gamma$ 对应。这个过渡律只描述 $\gamma,\omega$ 都小的区域；当 $\omega$ 接近 $\Omega$ 时，振荡支的受迫放大必须另看，不能把两个频带用同一个低频近似解释。

## 23.3　用能量检查相位符号

对实的周期响应，将动量和质量方程分别乘 $H\mathbf U$、$g\eta$ 并取空间与时间周期平均。平移的能流和能量的时间导数均无净贡献，因此输入功率恰等于 Rayleigh 耗散。对上述单模态，按复幅度的平均乘积规则（实部乘积的周期均值是复幅度与共轭幅度乘积实部的一半），每单位水平面积和每单位流体密度的平均为
$$
  \frac{H}{2}\operatorname{Re}[(-iK\Phi_0)\overline{U_\parallel}]
     =\frac{\omega|\Phi_0|^2}{2g}\operatorname{Im}\mathcal T_\gamma
     =\frac{\gamma H}{2}(|U_\parallel|^2+|U_\perp|^2).
 \tag{23.5}
$$
这里由第一条 (23.1) 得 $U_\parallel=\omega E/(HK)$；再把 $E=-\mathcal T_\gamma\Phi_0/g$ 代入左端取实部，便得到中间的虚部正号。若 $\Phi_0\ne0$，(23.1) 不容许两个速度同时为零；所以对 $\omega>0$，$\operatorname{Im}\mathcal T_\gamma>0$。若改用 $e^{+i\omega t}$ 的约定，复传递被共轭，虚部符号反转，而同一物理耗散值保持。这个检验能避免把相位符号写对幅值、却把平均能量流写反。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1　无旋转的回归。** 直接在 (23.2) 置 $f=0$，化简传递函数并与第七章的一维受迫振子比较。两种低频、弱阻尼极限还不交换吗？

</div>

<div data-mb-exercise="ch23-ex02">

**23.2　静态势与静止水面。** 固定 $\gamma>0$、$\Phi$ 不随时间且空间波数 $K>0$。从 (23.1) 在 $\omega=0$ 的方程求静态水位及速度，解释为何空间常量势不能用该系数推断平均海面。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3　两时标相近时的复响应。** 取 $\alpha=1/2$，让 $\omega=\gamma\downarrow0$。由 (23.4) 求复极限及其模，说明它与先后取两个单独极限的值都不同。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4　在 Poincaré 本征频率上取小阻尼。** 固定 $f\ne0$ 与 $K>0$，令 $\omega=\Omega$。求 $\gamma|\mathcal T_\gamma|$ 当 $\gamma\downarrow0$ 的极限；核对这不是 (23.4) 描述的低频范围。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5　从虚部直接读取平均耗散。** 用 (23.1) 把 $|U_\parallel|^2+|U_\perp|^2$ 用 $|\mathcal T_\gamma|^2$ 表示，代入 (23.5)，得到 $\operatorname{Im}\mathcal T_\gamma/|\mathcal T_\gamma|^2$ 的表达式并核对它为正。

</div>

[查看习题解答](SOLUTIONS.md#第二十三章)
