# 第二十七章　如果知道各频率吸收了多少，还能反推出怎样的色散

上一章能分别画出介电响应的实部与虚部，但两条曲线不能独立决定。一个只接收过去输入的线性介质，对频率的复响应有解析结构；这个结构把吸收的整条曲线与色散联系起来。本章先用上半平面的小半圆核对关系中的符号，再找出两条可直接检验模型的吸收面积公式，并解释阻尼趋于零后面积为何不一定消失。

## 27.1　上半平面半圆的绕法决定正负号

沿用[上一章](26_causal_dielectric_polarization_debye_lorentz_and_passivity.md)的 $e^{-i\omega t}$ 约定，令 $H(z)=\chi(z)-\chi_\infty$。本章用一个足够处理 Debye、Lorentz 及其有限叠加的条件：$H$ 在闭上半平面附近解析、在大上半圆上统一满足 $H(z)=O(|z|^{-1})$，并有 $H(-\omega)=\overline{H(\omega)}$。若实轴本身有极点，必须以某种边界值或分布极限处理，不能直接套下面的普通实函数积分。

**定理 27.1（色散主值关系）。** 在上述条件下，对任意实 $\omega$，
$$
 \begin{aligned}
 \operatorname{Re}H(\omega)&=\frac1\pi\operatorname{PV}\!
     \int_{-\infty}^{\infty}\frac{\operatorname{Im}H(\xi)}{\xi-\omega}\,d\xi,\\
 \operatorname{Im}H(\omega)&=-\frac1\pi\operatorname{PV}\!
     \int_{-\infty}^{\infty}\frac{\operatorname{Re}H(\xi)}{\xi-\omega}\,d\xi.
 \end{aligned}
 \tag{27.1}
$$

**证明。** 对 $H(z)/(z-\omega)$ 的上半圆轮廓积分，沿实轴从左向右走，在 $\omega$ 处用一个位于上半平面的小半圆绕开。小半圆从 $\omega-\epsilon$ 到 $\omega+\epsilon$ 顺时针转动，积分趋 $-i\pi H(\omega)$；大半圆的积分由 $O(R^{-2})$ 的被积函数乘 $O(R)$ 的弧长，趋零。整个区域没有极点，故实轴主值积分为 $i\pi H(\omega)$。取实、虚两部分就得 (27.1)。$\square$

实部为偶、虚部为奇，合并正负频率后，第一条也可写成
$$
 \operatorname{Re}\chi(\omega)-\chi_\infty
   =\frac2\pi \operatorname{PV}\int_0^\infty
      \frac{\nu\,\operatorname{Im}\chi(\nu)}{\nu^2-\omega^2}\,d\nu .
 \tag{27.2}
$$
当 $\omega=0$ 时，若 $H$ 在原点解析，$\operatorname{Im}H(\nu)=O(\nu)$，因此右边没有原点发散。因果色散关系的更一般论证可参见 [Toll](https://doi.org/10.1103/PhysRev.104.1760)；上面只证明了满足明确衰减条件的这个版本。

## 27.2　静态响应和高频尾各自约束一种吸收面积

**定理 27.2（两个不同的和规则）。** 在定理 27.1 的假设下，
$$
 \int_0^\infty\frac{\operatorname{Im}\chi(\nu)}{\nu}\,d\nu
    =\frac{\pi}{2}[\chi(0)-\chi_\infty].
 \tag{27.3}
$$
若另有 $H(z)=-S/z^2+O(|z|^{-3})$ 在大上半圆上一致成立，且 $S$ 为实数，则
$$
 \int_0^\infty \nu\,\operatorname{Im}\chi(\nu)\,d\nu=\frac{\pi S}{2}.
 \tag{27.4}
$$

**证明。** 第一个是 (27.2) 在 $\omega=0$ 的取值，且 $\chi(0)$ 由实核对称性为实。第二个对 $zH(z)$ 在上半圆做没有凹口的闭合积分。大弧上 $zH(z)=-S/z+O(|z|^{-2})$，逆时针半圆给 $-i\pi S+o(1)$；于是对称实轴积分趋 $i\pi S$。因 $\operatorname{Re}[\nu H(\nu)]$ 为奇函数，只余由正频部分加倍得到的虚部。它在高频为 $O(\nu^{-2})$，因为 $-S/\nu$ 那项纯实；在零附近也可积，故得到 (27.4)。$\square$

Lorentz 通道有 $S=f$，而且静态差是 $f/\omega_0^2$。于是这两种吸收面积对任意 $\gamma>0$ 都不随阻尼变化，只是吸收在频率上重新分布。Debye 通道只有一阶高频衰减，(27.3) 仍有效，但 $\nu\operatorname{Im}\chi_{\rm D}(\nu)$ 趋向正的常数，(27.4) 不适用且左边积分发散。不能把第一条推成任意权重的吸收和规则。

## 27.3　让阻尼趋零，吸收面积会集中到一点

**命题 27.3（Lorentz 的零阻尼集中极限）。** 固定 $f,\omega_0>0$，对 $\gamma>0$ 定义正频率上的概率测度
$$
 d\mu_\gamma(\nu)=\frac{2}{\pi f}\,\nu\operatorname{Im}\chi_{\rm L}(\nu)\,d\nu .
$$
则当 $\gamma\downarrow0$，$\mu_\gamma$ 弱收敛到频率 $\omega_0$ 处的点质量。

**证明。** 由正的虚部和 (27.4)，测度非负且总质量一。关于任意固定小邻域 $|\nu-\omega_0|<\epsilon$，在其外有
$$
 \frac{d\mu_\gamma}{d\nu}
 \le \frac{2\gamma}{\pi}\frac{\nu^2}{(\omega_0^2-\nu^2)^2}.
$$
右端去掉 $\gamma$ 后在邻域外可积：零端有界，在无穷端是 $O(\nu^{-2})$，且没有留下极点。因此邻域外的质量趋零。结合总质量一，对任意有界连续测试函数，先把邻域选到函数值接近其在 $\omega_0$ 处的值，再令 $\gamma\downarrow0$，得到弱收敛。$\square$

虽然离开 $\omega_0$ 的每个固定频率处，吸收虚部都趋零，但加权谱面积没有趋零。若将极限函数错当成除了孤立一点外恒为零的普通吸收曲线，就会在积分中把这一份集中质量整块丢掉。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　小半圆积分是顺还是逆。** 设 $z=\omega+\epsilon e^{i\phi}$，写明上半平面凹口的 $\phi$ 方向，直接计算小弧的极限，并核对由此得到的虚部关系的负号。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　Debye 静态面积能不能直接积出来。** 对一个 $\Delta\chi,\tau>0$ 的 Debye 通道，直接计算 $\int_0^\infty\operatorname{Im}\chi(\nu)d\nu/\nu$，再判断 $\int_0^\infty\nu\operatorname{Im}\chi(\nu)d\nu$。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　两个振子各贡献多少面积。** 取两个参数 $(f_j,\gamma_j,\omega_j)$ 均为正的 Lorentz 通道相加，分别求 (27.3) 与 (27.4) 的积分。说明把其中一个振子的阻尼加倍后，哪些结论保持不变。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　不用归一权重时，零阻尼的虚部质量是多少。** 对支撑在正半轴某个紧子区间的连续测试函数 $\varphi$，求 $\lim_{\gamma\downarrow0}\int_0^\infty\varphi(\nu)\operatorname{Im}\chi_{\rm L}(\nu)\,d\nu$。然后单独说明 (27.3) 所给的静态面积为何不能只由逐点收敛来取极限。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　哪种远端衰减决定能不能用高频和规则。** 若 $\chi=\chi_\infty+\chi_{\rm D}+\chi_{\rm L}$，其中 Debye 权重为正，证明静态和规则仍满足，但总响应不满足有限的第一频率矩。说明哪一通道对此负责。

</div>

[查看习题解答](SOLUTIONS.md#第二十七章)
