# 第二十六章　极化跟不上电场时，迟到的那部分怎样在每个周期耗能

前面的静电问题多把极化看成由此刻的电场立即决定。交变电场中，材料内部的松弛或振动有自己的时间尺度，于是电场和极化不再同相。虚部的正负到底取决于哪一个时间约定，又怎样与材料吸收的能量对应？本章通过两个能完整算出的线性模型，把时域记忆、频率响应和储能耗散联系起来。

## 26.1　因果核只看过去，约定时间相位为负号

在一个固定位置考虑标量线性介质，不考虑空间非局域效应。以 $\epsilon_0$ 为真空介电常数，用实因果核 $k$ 写瞬时项和有记忆项：
$$
 P(t)=\epsilon_0\left[\chi_\infty E(t)+\int_0^\infty k(s)E(t-s)\,ds\right] .
$$
这里 $E$ 是输入电场，$P$ 是极化，$\chi_\infty$ 为实数。若 $E(t)=\operatorname{Re}(E_0e^{-i\omega t})$，则频率响应为
$$
 \chi(\omega)=\chi_\infty+\int_0^\infty k(s)e^{i\omega s}\,ds .
 \tag{26.1}
$$
过去时刻 $t-s$ 使这里的积分指数是正号。若 $k\in L^1(0,\infty)$，对复频率 $z$ 且 $\operatorname{Im}z>0$，$e^{izs}$ 有指数衰减；在任意内紧集可逐次对 $z$ 求导（多出来的 $s^j$ 仍被预留的指数衰减控制），所以把频率换成 $z$ 后得到上半平面解析的响应。实核又使 $\chi(-\omega)=\overline{\chi(\omega)}$。

**命题 26.1（正频率虚部是平均做功的符号）。** 对周期稳态，物质极化从电场收到的平均功率密度为
$$
 \overline{E\dot P}=\frac{\epsilon_0\omega}{2}\operatorname{Im}\chi(\omega)\,|E_0|^2 .
 \tag{26.2}
$$

**证明。** 极化振幅为 $\epsilon_0\chi E_0$，极化电流 $\dot P$ 的振幅为 $-i\omega\epsilon_0\chi E_0$。同频两个实量的乘积平均为一半复振幅与另一复振幅共轭之积的实部，因此结果是 $\frac12\operatorname{Re}(i\omega\epsilon_0\bar\chi)|E_0|^2$，即 (26.2)。$\square$

在这个相位约定下，正频下的正虚部对应吸收；如果改用 $e^{+i\omega t}$ 约定，响应虚部会换号，而做功的物理符号不能换号。[Maxwell 能量平衡](08_maxwell_energy_sources_and_conductivity.md)中的物质电流做功在这里就是 $E\dot P$。

## 26.2　Debye 松弛把做功分为充入储能和即时耗散

单一 Debye 通道令 $\tau>0,\Delta\chi>0$，取
$$
 \tau\dot P+P=\epsilon_0\Delta\chi\,E .
$$
从过去静置的初态解这个一阶方程，得到因果核 $k(s)=(\Delta\chi/\tau)e^{-s/\tau}$（$s>0$）。不另计瞬时项时，
$$
 \chi_{\rm D}(z)=\frac{\Delta\chi}{1-i z\tau},\qquad
 \operatorname{Im}\chi_{\rm D}(\omega)=\frac{\Delta\chi\,\omega\tau}{1+\omega^2\tau^2}.
$$
极点是 $-i/\tau$，在下半平面。正实频率下，虚部在 $\omega\tau=1$ 达最大；这个说法指的是虚部，不是式 (26.2) 中还要乘 $\omega$ 的功率密度。

乘方程以 $\dot P/(\epsilon_0\Delta\chi)$，可直接得到
$$
 E\dot P
 =\frac{d}{dt}\frac{P^2}{2\epsilon_0\Delta\chi}
  +\frac{\tau}{\epsilon_0\Delta\chi}(\dot P)^2 .
 \tag{26.3}
$$
因此，从静置开始直到任意时刻，电场净做功等于非负储能加非负耗散积分，而不只是在正弦稳态才有被动性。瞬时极化项若另加回来，对有限时段的功贡献为 $\epsilon_0\chi_\infty E^2/2$ 的端点差；它不贡献周期平均损耗。

## 26.3　Lorentz 惯性使储能分成两项，却保留相同的耗散符号

**定理 26.2（单个阻尼极化振子的响应和能量）。** 设 $f>0,\gamma>0,\omega_0>0$，并取
$$
 \ddot P+\gamma\dot P+\omega_0^2 P=\epsilon_0 f E .
$$
其因果响应和时域能量恒等式分别为
$$
 \chi_{\rm L}(z)=\frac{f}{\omega_0^2-z^2-i\gamma z},\qquad
 E\dot P=\frac{d}{dt}\frac{(\dot P)^2+\omega_0^2 P^2}{2\epsilon_0 f}
          +\frac{\gamma}{\epsilon_0 f}(\dot P)^2 .
 \tag{26.4}
$$
所以正频率下 $\operatorname{Im}\chi_{\rm L}(\omega)>0$，周期平均吸收为正。

**证明。** 零初态受迫方程的冲激支撑在 $s\ge0$，齐次时间特征根的实部都严格负（由 $\gamma,\omega_0>0$）。用 $e^{-izt}$ 代入振幅方程即得响应；直接乘微分方程以 $\dot P/(\epsilon_0 f)$ 即得能量式。最后分母写为实部减去 $i\gamma\omega$，取倒数的虚部为
$f\gamma\omega/[(\omega_0^2-\omega^2)^2+\gamma^2\omega^2]$，在 $\omega>0$ 时为正。$\square$

Debye 的静态差为 $\Delta\chi$，在大频率呈一阶衰减；Lorentz 的静态值为 $f/\omega_0^2$，在大频率呈二阶衰减。下一章会看这两种不同的远端行为，分别允许哪种吸收面积有限。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　阶跃以后才有记忆。** 给 Debye 方程输入 $E(t)=E_0\mathbf1_{\{t\ge0\}}$，求 $P(t)$，并用得到的冲激核重新积分核对 $\chi_{\rm D}(z)$。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　虚部最大不等于平均功率最大。** 对 Debye 响应，求正频率上 $\operatorname{Im}\chi_{\rm D}$ 的唯一最大点，再求 $\omega\operatorname{Im}\chi_{\rm D}$ 的单调性和高频极限。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　阻尼很大时，极点会不会上移到上半平面。** 求 Lorentz 响应的两个极点，分别讨论 $\gamma<2\omega_0$、$\gamma=2\omega_0$、$\gamma>2\omega_0$，验证三种情形仍只有下半平面极点。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　不看频谱，也能核对被动吗。** 对从静置开始的 Lorentz 模型，将时域能量式积分到任意有限时刻，说明储能与不可逆做功的各自符号。再解释一个周期后，为什么储能的净变化为零。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　用 Parseval 检查频域与时域的符号。** 取实光滑紧支撑电场，采用 $\widehat E(\omega)=\int_{\mathbb R}e^{i\omega t}E(t)dt$。求全时段净功的频域积分，并指出实瞬时项为何不进入它。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
