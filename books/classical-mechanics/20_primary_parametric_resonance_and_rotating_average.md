# 第二十章　频率只轻轻晃动，什么时候会打在共振上

上一章用两次突然的频率切换说明了参数可以给振子持续注入能量。现在让频率平滑地小幅变化，不再把半圈的矩阵直接乘出来。若变化的周期接近振子相位翻转一次所用的时间，每圈原始状态大致只乘一个负号；真正决定增长的，是这圈里那些本来很小、却在旋转坐标中合并起来的项。

## 20.1 去掉未扰动的匀速旋转

取无量纲时间 $s$，考虑周期为 $\pi$ 的方程
$$
x''+\left(1+\epsilon(\delta+2q\cos 2s)\right)x=0 ,
\tag{20.1}
$$
其中 $\delta,q$ 是固定实参数、$\epsilon>0$ 小。$\delta$ 是频率失谐读数，不是某个初相位；$q$ 调节周期项，正负均可。取 $\epsilon$ 足够小，系数始终正。设 $X=(x,x')^{\mathsf T}$。在 $\epsilon=0$ 时，流是
$$
R(s)=\begin{pmatrix}\cos s&\sin s\\-\sin s&\cos s\end{pmatrix}.
$$
用 $X=R(s)Y$ 移去这份未扰动的旋转，记 $h(s)=\delta+2q\cos 2s$，得到
$$
Y'=\epsilon G(s)Y,\qquad
G(s)=h(s)\begin{pmatrix}
\sin s\cos s & \sin^2s\\
-\cos^2s &-\sin s\cos s
\end{pmatrix}.
\tag{20.2}
$$
这可直接从 $R(-s)\begin{pmatrix}0&0\\-h(s)&0\end{pmatrix}R(s)$ 展开。因为 $R(\pi)=-I$，一周期的原坐标矩阵 $P_\epsilon$ 等于旋转坐标一圈矩阵的负值。

**引理 20.1（旋转坐标的整圈一阶项）。** 有
$$
-P_\epsilon=I+\epsilon H+O(\epsilon^2),\qquad
H=\frac{\pi}{2}
\begin{pmatrix}
0&\delta-q\\
-(\delta+q)&0
\end{pmatrix}.
\tag{20.3}
$$
误差在固定的有界 $(\delta,q)$ 集合上可取一致。

**证明。** 令 $\Phi$ 是（20.2）在零点归一为 $I$ 的矩阵解。记 $C=\sup_{[0,\pi]}\|G\|$。由 $\Phi=I+\epsilon\int_0^sG(u)\Phi(u)\,du$ 得 $\|\Phi(s)\|\le e^{\epsilon Cs}$，并有 $\|\Phi(s)-I\|\le\epsilon C s e^{\epsilon Cs}$。再代一次积分式，得到
$$
\left\|\Phi(\pi)-I-\epsilon\int_0^\pi G(u)\,du\right\|
\le \frac{\epsilon^2 C^2\pi^2}{2} e^{\epsilon C\pi}.
$$
对 $G$ 的对角项，$\sin s\cos s$ 和 $h(s)\sin s\cos s$ 的整圈积分均为零。非对角项分别用 $\sin^2s=(1-\cos2s)/2$、$\cos^2s=(1+\cos2s)/2$，及 $\int_0^\pi\cos^2(2s)\,ds=\pi/2$，便得到（20.3）。引理只在一个固定周期内作积分，并未先对任意长时间的 $Y$ 假定保持不变。

## 20.2 不能只看总矩阵的一阶迹，要看分裂方向

式（20.3）的一阶矩阵 $H$ 的迹为零；所以 $\operatorname{tr}P_\epsilon=-2+O(\epsilon^2)$，这在一阶还区分不出是从 $-2$ 的哪一侧分开。看 $H$ 本身则能读出第一对特征方向。

**定理 20.2（主参数共振带的内外判定）。** 在固定 $\delta,q$ 的条件下：

- 若 $|\delta|<|q|$，充分小的 $\epsilon>0$ 使一周期矩阵双曲；除稳定特征线外，解在周期端点指数增长，按 $s$ 的增长指数为
$$
\gamma_s=\frac{\epsilon}{2}\sqrt{q^2-\delta^2}+O(\epsilon^2).
\tag{20.4}
$$
- 若 $|\delta|>|q|$，充分小的 $\epsilon>0$ 使矩阵椭圆，所有解有界。
- 在 $|\delta|=|q|$ 时，上述一阶矩阵不足以判定类型。

**证明。** 用 $Z_\epsilon=(-P_\epsilon-I)/\epsilon$，它是实矩阵，且 $Z_\epsilon=H+O(\epsilon)$。由
$$
H^2=\frac{\pi^2}{4}(q^2-\delta^2)I
$$
及 $\operatorname{tr}H=0$，第一种情形中 $H$ 有两个不同实特征值 $\pm\ell$，其中 $\ell=\tfrac\pi2\sqrt{q^2-\delta^2}$。实二次特征式的判别式离零有正余量，故 $Z_\epsilon$ 也有两个实根，各为 $\pm\ell+O(\epsilon)$。$-P_\epsilon=I+\epsilon Z_\epsilon$ 的两根相应为 $1\pm\epsilon\ell+O(\epsilon^2)$，其增长根的对数除以周期 $\pi$ 给（20.4）。原矩阵只差一个整体负号，不改变模。第二种情形，$H$ 的一对特征值非实共轭，判别式在负侧；小 $\epsilon$ 时 $P_\epsilon$ 仍有非实共轭的根。原状态方程的第一阶矩阵迹为零，所以 $\det P_\epsilon=1$，共轭根的模只可能为一，依上一章分类可知有界。第三种情形 $H$ 的两根重合为零，下一阶项可能控制判别式，不能借第一、二种估计直接过界。

结论描述固定失谐点随着扰动变小时的类型，与边界保持正距离时才有一致判定。它不声称任何有限扰动的精确不稳定边界都正好等于 $|\delta|=|q|$。

## 20.3 恢复物理频率后的“接近二倍”

若物理时间 $t$ 上的方程为
$$
\ddot x+\omega_0^2\big(1+2\epsilon q_0\cos(\Omega t)\big)x=0,
\qquad \Omega=2\omega_0(1+\epsilon a),
$$
令 $s=\Omega t/2$，模型就变成（20.1），但参数改为
$$
\delta_\epsilon=\frac{(1+\epsilon a)^{-2}-1}{\epsilon}
=-2a+O(\epsilon),\qquad
q_\epsilon=q_0(1+\epsilon a)^{-2}=q_0+O(\epsilon).
$$
所以在 $2|a|<|q_0|$ 的严格一侧上，小扰动得到双曲型；在 $2|a|>|q_0|$ 的严格另一侧上，小扰动得到椭圆型。无量纲增长指数乘 $\Omega/2$ 即为物理时间指数。这里驱动进入系数、而不是出现在方程右侧当外力；“接近二倍”正因为系数一周期大致对应原振子的半圈旋转，而不是因为系统直接被一个同频的力推着走。

## 习题

<div data-mb-exercise="ch20-ex01">

**1.** 令 $q=0$。直接求一周期类型，与定理 20.2 在 $\delta\ne0$ 时比较；在 $\delta=0$ 这一特殊点，精确矩阵是什么？

</div>

<div data-mb-exercise="ch20-ex02">

**2.** 令 $\delta=0,q>0$。求 $H$ 的两条初始特征方向，指出增长轴在 $\epsilon\to0$ 时趋向哪一条，并核对增长指数。若 $q$ 换负号，哪条方向交换了角色？

</div>

<div data-mb-exercise="ch20-ex03">

**3.** 若将余弦相位改成 $\cos(2s+\varphi)$，证明同一个 $\epsilon$ 下的一周期特征值不变。提示：将原系数的起点移动到 $s=\varphi/2$，比较两份一周期矩阵。

</div>

<div data-mb-exercise="ch20-ex04">

**4.** 令物理驱动满足 $\Omega=2\omega_0+\epsilon \eta$。把离共振中心的严格一阶判据及带内物理时间增长指数都用 $\eta,\omega_0,q_0$ 写出，忽略更高阶项。

</div>

<div data-mb-exercise="ch20-ex05">

**5.** 取 $H_0=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$J_\pm=\begin{pmatrix}0&0\\\pm1&0\end{pmatrix}$，两组一周期模型矩阵为 $P_\pm=-\exp(\epsilon H_0+\epsilon^2J_\pm)$。证明二者都满足 $-P_\pm=I+\epsilon H_0+O(\epsilon^2)$、行列式为一，但一个双曲、另一个椭圆。这说明在共振带的一阶边界上需要多看什么？

</div>

[本章习题解答](SOLUTIONS.md#第二十章)
