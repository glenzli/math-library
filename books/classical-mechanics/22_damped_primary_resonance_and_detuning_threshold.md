# 第二十二章　接近两倍频率时，驱动要多强才压得住阻尼

无阻尼振子的频率轻轻一晃，只要晃动接近两倍自然频率，就可能每圈都给同一个相位加上一小份振幅。真正的振子有阻尼，而且驱动频率通常也不会刚好调准。两次减损分别来自阻尼和失谐，不能简单地把它们当成两个常数从增长率里一起减。本章先从完整一周期矩阵提取慢振幅，算出严格的主阶门槛，再指出恰落在这条门槛上时为什么还得继续算。

## 22.1　同一周期的旋转坐标

设自然角频率 $\omega_0>0$，固定实参数 $q,\delta$ 和阻尼参数 $g>0$，令 $\epsilon>0$ 足够小，$\Omega=\omega_0+\epsilon\delta/2>0$。研究
$$
x_{tt}+2\epsilon g x_t+
\bigl(\omega_0^2+\epsilon q\cos(2\Omega t)\bigr)x=0 .
\tag{22.1}
$$
这里 $\delta$ 是驱动角频率相对 $2\omega_0$ 的失谐系数；实际失谐为 $\epsilon\delta$。按上一章令 $x=e^{-\epsilon g t}y$，再令 $\tau=\Omega t$。除去阻尼后的方程用 $\tau$ 写为
$$
y_{\tau\tau}+
\left[1+\epsilon h(\tau)+O(\epsilon^2)\right]y=0,\qquad
h(\tau)=\frac{q}{\omega_0^2}\cos(2\tau)-\frac{\delta}{\omega_0}.
\tag{22.2}
$$
误差在 $\tau\in[0,\pi]$ 上一致，因为系数是 $(\omega_0^2-\epsilon^2g^2+\epsilon q\cos2\tau)/\Omega^2$ 的展开。$\tau$ 的一周期始终长 $\pi$，不必把随 $\epsilon$ 变的物理周期近似成不变后再计算。

用无扰动振子矩阵
$$
R(\tau)=\begin{pmatrix}\cos\tau&\sin\tau\\-\sin\tau&\cos\tau\end{pmatrix}
$$
写 $(y,y_\tau)^{\mathsf T}=R(\tau)z$。代入 (22.2) 后，慢坐标满足 $z'=(\epsilon B(\tau)+O(\epsilon^2))z$，其中撇表示 $\tau$ 导数，且
$$
B(\tau)=h(\tau)
\begin{pmatrix}
\sin\tau\cos\tau&\sin^2\tau\\
-\cos^2\tau&-\cos\tau\sin\tau
\end{pmatrix}.
$$
若 $\overline B=\pi^{-1}\int_0^\pi B(\tau)\,d\tau$，则慢坐标的一周期矩阵是 $I+\epsilon\pi\overline B+O(\epsilon^2)$。证明是将基本解的积分方程迭代一次：在固定周期上基本解与 $I$ 相差 $O(\epsilon)$，把这个差再次代到一阶积分里只贡献 $O(\epsilon^2)$。端点处 $R(\pi)=-I$，这个负号会翻转周期乘子的相位，却不改变模长。

## 22.2　失谐进根号，阻尼在根号外面

记
$$
a=\frac{q}{4\omega_0},\qquad d=\frac{\delta}{2}.
$$
将 $\sin^2\tau=(1-\cos2\tau)/2$、$\cos^2\tau=(1+\cos2\tau)/2$ 用于一周积分，得到
$$
\omega_0\overline B=
\begin{pmatrix}0&-d-a\\d-a&0\end{pmatrix}.
\tag{22.3}
$$
对角项平均为零；把驱动与转动同频的项相乘后，常数项才留下。这个二阶矩阵的特征值满足 $\lambda^2=a^2-d^2$。

**定理 22.1（主共振的阻尼门槛）。** 原方程最大振幅指数，即每单位物理时间的 $\log$ 最大周期乘子模长，满足
$$
\Gamma_{\max}(\epsilon)=
\epsilon\left(\sqrt{(a^2-d^2)_+}-g\right)+o(\epsilon),
\qquad s_+=\max(s,0).
\tag{22.4}
$$
因而当 $a^2>d^2+g^2$ 时，足够小的正 $\epsilon$ 下有指数增长；当 $a^2<d^2+g^2$ 时，所有解指数衰减。等号的一般情形不能由该主阶式断定。

**证明。** 慢坐标周期矩阵可写为 $I+\epsilon\pi(\overline B+O(\epsilon))$。括号内矩阵的特征值按重数趋向 $\overline B$ 的特征值；这从二次特征多项式系数连续即得，不要求两个极限特征值都相异。故取各乘子绝对值的对数，最大的一阶实部是 $\epsilon\pi\max\operatorname{Re}\operatorname{spec}(\overline B)+o(\epsilon)$。$R(\pi)$ 乘的负号和速度坐标从 $\tau$ 改回 $t$ 时的相似变换，都不改变这个值。除以物理周期 $T=\pi/\Omega$，一阶项变成 $\epsilon\sqrt{(a^2-d^2)_+}$。最后由 (21.2) 乘回物理阻尼，每单位物理时间恰减 $\epsilon g$。这给 (22.4)；当首项严格正或负时，余项不会改变其符号。证毕。

若 $a^2<d^2$，去阻尼方程的两个近似慢特征值是不同的纯虚数，足够小扰动后一周期实矩阵仍有一对非实乘子。其行列式为一，模长都正好是一，所以此处原振幅的指数衰减率恰为 $\epsilon g$，不是只有主阶如此。若 $a^2=d^2$，无阻尼的两根合并，主阶不能分辨它们后来是实是虚；但 $g>0$ 固定时，去阻尼指数是 $o(\epsilon)$，不能超过阻尼主项。这个根合并位置和 $a^2=d^2+g^2$ 的真正阻尼门槛是两条不同的边界。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1（正好两倍频率也有阈值）。** 令 $\delta=0$，求给定 $g,\omega_0$ 时 $|q|$ 的主阶激发门槛。代入 $\omega_0=2$、$g=1/10$、$q=6/5$，求振幅指数的一阶项。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2（失谐让共振窗口收窄）。** 固定 $\omega_0=2,q=8,g=3/4$，求主阶有增长的失谐区间；在 $\delta=1$ 处给出一阶增长率，在 $\delta=2$ 处判断稳定性。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3（两根合并不等于抵消阻尼）。** 取 $\omega_0=1,q=4,\delta=2$。求 (22.3) 的矩阵与特征值，并说明为什么 $g>0$ 时仍能判断指数衰减，但 $g=0$ 时不应仅凭这张矩阵给严格判定。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4（改驱动初相，不改一周期谱）。** 把 (22.1) 中的 $\cos(2\Omega t)$ 改成 $\cos(2\Omega t+\phi)$。证明这一变更不仅使主阶门槛相同，而且在相同 $\epsilon$ 下使两个精确周期乘子都不变。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5（最先增长的相位是哪一个）。** 令 $\delta=0,q>0$、$0<g<a$。求 (22.3) 两个慢模的方向，将其在 $\tau=0$ 翻译为原状态的领先阶速度与位移之比。为什么不是任意初相都沿增长模运动？

</div>
