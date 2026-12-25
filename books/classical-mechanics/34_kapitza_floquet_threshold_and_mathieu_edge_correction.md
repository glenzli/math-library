# 第三十四章　倒摆的线性阈值：平均刚好抵消时，实际仍有弱不稳定

只从平均势能看，驱动速度超过某个阈值就能形成倒立小阱。这给了方向，却还没回答两个问题：原时变线性系统是否真的长期有界，以及把驱动精确放在这个平均阈值上会怎样。第一个可以用单周期矩阵的迹判定，只要利用它保持面积，就不用求完二阶矩阵。第二个要观察比平均运动小一阶的谱边移动。我们把倒立线性化写成周期 Sturm–Liouville 问题，用低阶 Fourier 模算出这项移动；它的符号决定了平均曲率为零时，原方程仍在哪一侧。

## 1　从有界动量方程得到真正的一周期判据

用上一章的参数 $c=g/\ell,\ B=\gamma^2/2$，令 $q_{\rm e}$ 是 $0$ 或 $\pi$、$\sigma=\cos q_{\rm e}=\pm1$。对正则变量在 $(q_{\rm e},0)$ 线性化：
$$
 \frac{d}{dt}\binom{x}{p}
 =
 A(\tau)\binom{x}{p},\qquad
 A(\tau)=
 \begin{pmatrix}
 \sigma\gamma\sin\tau&1\\
 -\sigma c-\gamma^2\sin^2\tau&-\sigma\gamma\sin\tau
 \end{pmatrix},\qquad \tau=t/\varepsilon.
 \tag{34.1}
$$

**命题 34.1（离开边界的精确小周期判断）。** 设 $T_\varepsilon=2\pi\varepsilon$，真实单周期矩阵为 $M_\varepsilon$。对固定 $c,\gamma$，
$$
 \operatorname{tr}M_\varepsilon=2-T_\varepsilon^2(\sigma c+B)+O(\varepsilon^3).
 \tag{34.2}
$$
若 $\sigma c+B>0$，足够小的 $\varepsilon$ 下线性方程所有解有界；若 $\sigma c+B<0$，有一个增长模。前一种情形的慢 Floquet 角频率趋于 $\sqrt{\sigma c+B}$；后一种的增长指数趋于 $\sqrt{-\sigma c-B}$。

**证明。** 线性系统的系数在正则变量中一致有界，积分方程给 $M_\varepsilon=I+\int_0^{T_\varepsilon}A(t/\varepsilon)dt+O(T_\varepsilon^2)=I+T_\varepsilon\bar A+O(T_\varepsilon^2)$。$\bar A$ 的两个对角元为零，另外两个为 $1$ 与 $-\sigma c-B$。由于 $\operatorname{tr}A=0$，Liouville 公式给 $\det M_\varepsilon=1$。对二阶矩阵有 $\operatorname{tr}M_\varepsilon=2-\det(M_\varepsilon-I)$，因而只用一阶矩阵就能得 (34.2)。若迹在 $(-2,2)$，两乘子为相异共轭单位根，整数周期的矩阵幂有界，周期内也有界；若迹大于 $2$，有一实乘子大于一。分别展开 $\cos$、$\cosh$ 反解每周期相角或对数增长率，再除以 $T_\varepsilon$ 即得极限。正则动量与原角速度的线性变换是周期的可逆三角变换，回到相同驱动相位时给相似矩阵，故原方程同判据。$\square$

向下位置 $\sigma=1$ 时总在靠近原点的稳定部分；向上位置 $\sigma=-1$ 时，上式在 $B=c$ 的二阶项恰好为零。此时应当进一步直接计算谱边。

## 2　快速时间下的周期特征值

只考虑倒立位置，原角度线性方程在 $\tau=t/\varepsilon$ 下为
$$
 -x_{\tau\tau}-\delta\cos\tau\, x=\lambda x,\qquad
 \delta=\varepsilon\gamma,\qquad \lambda=-c\varepsilon^2 .
 \tag{34.3}
$$
先把 $\lambda$ 当独立的谱参数，把 $2\pi$ 周期特征值中从零延伸出的简单支记为 $\lambda_0(\delta)$。

**命题 34.2（周期谱边的四阶系数）。** 当 $\delta\to0$，
$$
 \lambda_0(\delta)=-\frac{\delta^2}{2}+\frac{7\delta^4}{32}+O(\delta^6).
 \tag{34.4}
$$

**证明。** 在 $\delta=0$，周期算子的零特征函数为常数，其余周期 Fourier 模从特征值 $1$ 开始。令特征函数 $x=1+h$、$\langle h\rangle=0$，把 (34.3) 当作从零均值周期 $H^2$ 函数及 $\lambda$ 到 $L^2$ 的方程。线性化 $(h,\lambda)\mapsto-h''-\lambda$ 可逆，故有归一化的唯一近零解析支。初值方程对反射 $\tau\mapsto-\tau$ 不变，故特征函数可取实偶；平移 $\tau\mapsto\tau+\pi$ 将 $\delta$ 换成 $-\delta$，故 $\lambda_0$ 偶于 $\delta$。写 $x=\sum_{n\in\mathbb Z}a_n e^{in\tau}$，$a_{-n}=a_n,\ a_0=1$，则
$$
 (n^2-\lambda_0)a_n=\frac{\delta}{2}(a_{n-1}+a_{n+1}),\qquad
 \lambda_0=-\delta a_1.
$$
一阶方程 $-h_1''=\cos\tau$ 给 $a_1=\delta/2+O(\delta^3)$，$a_3=O(\delta^3)$；这里奇偶阶来自上述半周期平移。再由 $n=2$ 得 $a_2=\delta^2/16+O(\delta^4)$。因此
$$
 a_1=\frac{\delta}{2}\frac{1+a_2}{1-\lambda_0}
     =\frac{\delta}{2}-\frac{7\delta^3}{32}+O(\delta^5),
$$
乘 $-\delta$ 得 (34.4)。$\square$

用 $z=\tau/2$ 可换成 Mathieu 标准式 $x_{zz}+(a-2q_{\rm m}\cos 2z)x=0$，此处 $a=4\lambda,\ q_{\rm m}=-2\delta$。可与 [NIST DLMF 的 Mathieu 小参数表](https://dlmf.nist.gov/28.6#E1) 比较，两套尺度的系数一致。

## 3　平均边界与真实边界相差多少

**定理 34.3（倒立线性阈值修正）。** 在 $c>0$ 固定、$\varepsilon$ 足够小、$\gamma^2$ 在 $2c$ 的固定小邻域时，倒立的线性有界区在阈值
$$
 \gamma_c^2(\varepsilon)=2c+\frac74 c^2\varepsilon^2+O(\varepsilon^4)
 \tag{34.5}
$$
之上；其下存在增长模。在平均阈值 $\gamma^2=2c$，真实方程仍在线性不稳定侧。处于真实边界时，有一个非零周期解、而另一个独立解每周期累积一份周期解，所以不属于所有解有界的区域。

**证明。** 用 $\Delta(\lambda,\delta)$ 记 (34.3) 的单周期迹。ODE 的积分方程给 $\Delta$ 对参数解析。$\delta=0$ 时 $\Delta(\lambda,0)=2\cos(2\pi\sqrt{\lambda})$，其在零点的解析导数为 $-4\pi^2$。故在小邻域内 $\partial_\lambda\Delta<0$，且周期特征值处 $\Delta(\lambda_0(\delta),\delta)=2$。在那里以下的迹大于 $2$；以上的迹小于 $2$ 且仍大于 $-2$。所以精确判据由 $\lambda-\lambda_0(\delta)$ 的号给出：
$$
 \lambda-\lambda_0(\delta)
 =(\gamma^2/2-c)\varepsilon^2-\frac7{32}\gamma^4\varepsilon^4+O(\varepsilon^6).
$$
除以 $\varepsilon^2$，利用偶解析展开和对 $\gamma^2$ 的非零导数，零点可解为 (34.5)。特别是把 $\gamma^2$ 恰取 $2c$ 时，首个不消失的项为负。边界上的归一化周期特征函数 $x_0$ 对小 $\delta$ 在 $H^2$ 上接近 $1$，故处处正。降阶得到第二解 $x_0(\tau)\int_0^\tau x_0(v)^{-2}dv$，其积分每周期增加正数；这也说明不能仅凭 $\Delta=2$ 把该边界判定为稳定。$\square$

这里判定的是刚杆摆理想模型的**线性**方程，且修正只在高速、小幅比例的指定极限中适用；不把它当成含摩擦、冲击或任意幅度的规则，也不推出非线性全局稳定。

## 4　习题

<div data-mb-exercise="ch34-ex01">

**34.1　为什么迹能从一阶矩阵确定到二阶。** 若 $M(T)=I+TA+O(T^2)$ 且 $\det M(T)=1$，直接推出 $\operatorname{tr}M(T)=2-T^2\det A+O(T^3)$。给一个若不要求 $\det M(T)=1$ 就得不出这式子的例子。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　一般零均值波形的最低谱边。** 把 (34.3) 的 $\cos\tau$ 换成光滑实函数 $v(\tau)$，$\langle v\rangle=0$。在 $\delta$ 小的范围，求 $\lambda_0(\delta)$ 的二阶系数，用 $v$ 的 Fourier 系数表示；再对 $v=\cos\tau+\kappa\cos2\tau$ 算出具体值，并与上一章用原函数平方平均的条件核对。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　从标准 Mathieu 尺度换回。** 已知标准式的最低周期特征值 $a_0(q_{\rm m})=-q_{\rm m}^2/2+7q_{\rm m}^4/128+O(q_{\rm m}^6)$。请显式做自变量缩放并还原 (34.4)，指出为什么不能把四阶的 $7/128$ 直接代进物理阈值。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　平均阈值上实际长得有多慢。** 在 $\gamma^2=2c$ 时，用 $\partial_\lambda\Delta(0,0)=-4\pi^2$，求真实增长指数按物理时间计的首项。说明为什么这个增长不能由固定有限时长内的平均误差界排除。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　把速度阈值改写成支点位移阈值。** 固定 $\ell,g$，用 $\Omega=1/\varepsilon$ 和位移幅度 $a=\ell\gamma/\Omega$ 写出倒立线性稳定的临界位移幅度 $a_c(\Omega)$ 到第一个修正项。指出当 $\Omega$ 增加时，阈值的支点速度幅度与位移幅度分别趋向什么。

</div>
