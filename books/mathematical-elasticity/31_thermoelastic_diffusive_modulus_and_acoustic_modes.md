# 第三十一章　热扩散赶得上振动时，刚度怎样过渡，为什么会损失机械能

等温与绝热是两个极端。若温度的一小块高低起伏能在一个振动周期内扩散开，应变看见的就接近等温刚度；若来不及，材料更接近等熵响应。中间情况的关键不只是刚度大小介于两者之间，温度响应还会滞后，让应力与应变不再完全同相。本章用直杆的一个 Fourier 模式把刚度增量、损耗功率与声学衰减接在同一套方程里。

## 31.1　传热方程给出频率依赖的模量

沿用第30章的一维模型，记 $\kappa>0$ 为导热系数、$D=\kappa/c_e$ 为热扩散率，$\Delta E=E_S-E_T=T_0b^2/c_e$。在直杆的线性无热源模型中，热平衡写为 $T_0\partial_t s=\kappa\partial_x^2\theta$。代入 (30.2) 得
$$
                c_e\partial_t\theta+T_0 b\,\partial_t e
                                    =\kappa\partial_x^2\theta.
\tag{31.1}
$$
设外部约束施加单一应变模式 $\operatorname{Re}(\widehat e\,e^{i(kx+\omega t)})$，取 $\omega>0$，以同一形式记温度和应力的复幅值。

**定理 31.1（热扩散模量与损耗因子）。** 对此受迫稳态，
$$
  E^*(\omega,k)=\widehat\sigma/\widehat e
       =E_T+\Delta E\,\frac{i\omega}{Dk^2+i\omega},\qquad
  \begin{aligned}
      \operatorname{Re}E^*&=E_T+\Delta E\,\frac{\omega^2}{(Dk^2)^2+\omega^2},\\
      \operatorname{Im}E^*&=\Delta E\,\frac{Dk^2\omega}{(Dk^2)^2+\omega^2}.
  \end{aligned}
\tag{31.2}
$$
对 $k\ne0$，当 $\omega\ll Dk^2$ 时储能部分接近 $E_T$，当 $\omega\gg Dk^2$ 时接近 $E_S$；若 $\Delta E>0$，损耗部分在 $\omega=Dk^2$ 达到 $\Delta E/2$。

**证明。** (31.1) 变成 $(\kappa k^2+i\omega c_e)\widehat\theta=-T_0b\,i\omega\widehat e$。消去温度并用 $\widehat\sigma=E_T\widehat e-b\widehat\theta$，即得 (31.2)。实虚部分用复共轭化分母得到。对 $Dk^2>0$，令 $r=\omega/(Dk^2)$，损耗比例为 $r/(1+r^2)\le1/2$，恰在 $r=1$ 取等。$\square$

按本章 $e^{i\omega t}$ 的记号，周期平均的机械功率密度是
$$
          \overline{\sigma\,\partial_t e}
              =\frac{\omega}{2}\operatorname{Im}E^*|\widehat e|^2 .
\tag{31.3}
$$
这是取 $\frac12\operatorname{Re}(\widehat\sigma\,\overline{i\omega\widehat e})$ 的结果，符号不能从采用 $e^{-i\omega t}$ 的约定原样抄来。代入温度幅值还可核对它等于 $\kappa k^2|\widehat\theta|^2/(2T_0)$，即本线性模型里传热对应的正耗散。式 (31.2) 中若 $k=0,\omega>0$，没有导热梯度，模量直接为 $E_S$。

## 31.2　自由波的模态频率要同时解三个变量

施加应变与求自由波不是同一个问题。对自由杆，加上机械方程 $\rho_m u_{tt}=\partial_x\sigma$ 和 $e=\partial_xu$，其中 $\rho_m>0$ 是质量密度。对时间指数 $e^{\lambda t+ikx}$ 联立位移、应变和温度，消元或直接取行列式得
$$
   \rho_m\lambda^3+\rho_m Dk^2\lambda^2
              +E_S k^2\lambda+E_T Dk^4=0 .
\tag{31.4}
$$
直接取行列式的写法不排除 $\lambda=-Dk^2$，因此在无耦合时也保留热扩散模态。

**命题 31.2（波数非零时的稳定性）。** 若 $k\ne0$ 且 $b\ne0$，(31.4) 的全部根都在开左半平面。若 $b=0$，一对弹性模不衰减，另有一个纯扩散模态。

**证明。** 对每个 Fourier 模态的任意时间轨迹，设
$$
       \mathcal E=\frac12\left(\rho_m|\partial_t\widehat u|^2+
                  E_T|\widehat e|^2+\frac{c_e}{T_0}|\widehat\theta|^2\right).
$$
分别用速度及温度幅值乘机械方程和热方程，取实部、用 $\widehat e=ik\widehat u$，得到 $\partial_t\mathcal E=-(\kappa k^2/T_0)|\widehat\theta|^2$：两条方程中的耦合项正好相消。若一模态按 $e^{\lambda t}$ 演化，正能量和该等式排除 $\operatorname{Re}\lambda>0$。若 $\operatorname{Re}\lambda=0$，则 $\widehat\theta=0$，热方程给 $T_0 b\lambda\widehat e=0$。当 $\lambda\ne0$，$b\ne0$ 迫使 $\widehat e=0$；当 $\lambda=0$，机械方程也给 $ik E_T\widehat e=0$。在 $k\ne0$ 下都得到平凡模态，矛盾。若 $b=0$，(31.4) 分解为 $(\lambda+Dk^2)(\rho_m\lambda^2+E_Tk^2)=0$。$\square$

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　损耗峰处留下多少储能。** 取 $E_T=10,\Delta E=1,D=2,k=3$，求损耗峰的频率和该点 $E^*$ 的实部、虚部。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　低频与长波极限并不交换。** 若 $b\ne0$，分别求先令 $k\to0$ 再令 $\omega\downarrow0$，以及先令 $\omega\downarrow0$ 再令 $k\to0$ 的模量极限。用热扩散的时间尺度解释差别。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　从温度起伏复算机械耗散。** 用 $\widehat\theta$ 的表达式，把 (31.3) 的平均功率密度化成 $\kappa k^2|\widehat\theta|^2/(2T_0)$。为何即使 $b$ 是负数，功率仍不为负？

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　没有热耦合，哪些模态还存在。** 令 $b=0$ 且 $k\ne0$，写出自由波的三个特征指数，并区分观测位移与观测温度会读到哪些模态。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　长波的首个衰减项。** 设 $c_S^2=E_S/\rho_m$、$c_T^2=E_T/\rho_m$。对 $k\downarrow0$，令 $\lambda=kz$ 并除掉三次方程的 $k^3$，以 $k=0$ 的三个简单根为起点，求每条根曲线直到 $\lambda$ 的 $k^2$ 项。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
