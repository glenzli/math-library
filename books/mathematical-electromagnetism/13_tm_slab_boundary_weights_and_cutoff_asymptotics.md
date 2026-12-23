# 第十三章　TM 模：界面权重、交错次序与截止渐近

同一片薄膜，改变的不仅是场的极化方向。TM 模的连续量是带介电常数权重的法向导数，使它在同一归一化频率下更靠近外层传播阈值。本章固定同一频率与薄膜参数比较两类模式，再算这个差异在截止附近的量级。先从切向场的匹配找到根移动的方向，再追问外层的衰减长度如何增长。高阶模有一个非零的厚度阈值，基模却能存在于任意正厚度；这两种情形给出不同的增长速度。

## 13.1 TM 场的标量方程

沿用第十二章的三层对称薄膜、常磁导率 $\mu$ 和因子 $e^{i\beta x-i\omega t}$。令 $H_y=\Psi(z)$，其余磁场分量为零；不带时间与传播因子的电场分量为

$$
E_x=-\frac{i}{\omega\varepsilon}\Psi',\qquad
E_z=-\frac{\beta}{\omega\varepsilon}\Psi,\qquad E_y=0.
$$

这是从 $\nabla\times H=-i\omega\varepsilon E$ 的 $x,z$ 分量直接得到的。代入 $\nabla\times E=i\omega\mu H$ 的 $y$ 分量，得到

$$
(\varepsilon^{-1}\Psi')'
+\left(\omega^2\mu-\frac{\beta^2}{\varepsilon}\right)\Psi=0 .
$$

因此每一匀质层内仍有 $\Psi''+(k_\ell^2-\beta^2)\Psi=0$；在无自由面电流的界面，切向的 $H_y,E_x$ 连续，即 $\Psi,\varepsilon^{-1}\Psi'$ 连续。法向的电位移 $D_z=-\beta\Psi/\omega$ 也随之连续；不能要求法向电场本身连续。

**传播常数范围。** 对实数 $\beta>0$，非零束缚解仍必须满足 $k_2<\beta<k_1$。

**证明。** 当 $\beta\le k_2$ 时，外层是振荡解或仿射解，不能平方可积，除非外层场为零。由两个连续量都为零，内层初值也为零。当 $\beta\ge k_1$ 时，对方程乘 $\bar\Psi$，逐层积分分部并相加；界面项由上述连续性互相抵消，无穷远边界项由指数衰减消失，剩下
$$
\int_{\mathbb R}\left(\varepsilon^{-1}|\Psi'|^2+
     \frac{\beta^2-\omega^2\mu\varepsilon}{\varepsilon}|\Psi|^2\right)dz=0.
$$
两项都非负，因而 $\Psi'=0$，再由平方可积知 $\Psi=0$。同一 $\beta$ 的束缚解空间仍至多一维，因为右外层的衰减解只留一个系数，并唯一决定内层两个初值。反射不改方程与界面，故非零解必为偶或奇。

## 13.2 界面权重怎样移动根

保留 $u,w,V$ 的定义，令 $\rho=\varepsilon_2/\varepsilon_1\in(0,1)$。偶模的界面方程来自把 $\cos(uz/a)$ 接上右侧衰减指数；在 $z=a$，两边的加权导数分别是 $-u\sin u/(a\varepsilon_1)$ 和 $-w\cos u/(a\varepsilon_2)$，所以 $w=\rho u\tan u$。同样，奇模给出 $w=-\rho u\cot u$。

**同阶排序与跨阶交错。** 对每个满足 $j\pi/2<V$ 的整数 $j\ge0$，恰有一个 TM 根，并有
$$
u_{\mathrm{TE},j}<u_{\mathrm{TM},j},\qquad
\beta_{\mathrm{TE},j}>\beta_{\mathrm{TM},j},\qquad
w_{\mathrm{TE},j}>w_{\mathrm{TM},j}.
$$
若第 $j+1$ 支也存在，则还有 $\beta_{\mathrm{TM},j}>\beta_{\mathrm{TE},j+1}$。

**证明。** 把奇偶两式写为 $w=\rho u\tan(u-j\pi/2)$。有根的区间是 $j\pi/2<u<\min\{V,(j+1)\pi/2\}$；其余允许的 $u$ 上，相应正切或负余切均不为正，不能匹配 $w>0$。区间内右边严格增加，左边 $\sqrt{V^2-u^2}$ 严格减少。左端左边大于右边；在右端，或者左边趋零而右边为正，或者右边发散。于是各支恰有一根。TE 根用相同的式子但系数取 $1$；由于 $\rho<1$，在 TE 根处 TM 右边仍小于左边，所以 TM 根必须右移。$w=\sqrt{V^2-u^2}$ 与 $\beta=\sqrt{k_1^2-u^2/a^2}$ 都随 $u$ 严格减小。最后，第 $j$ 支的 $u$ 值小于公共阈值 $(j+1)\pi/2$，而第 $j+1$ 支的 $u$ 值大于它。

两种极化的截止点相同，皆为 $V=j\pi/2$，而同一 $V$ 下 TM 的 $w$ 较小、外层指数衰减长度 $a/w$ 较大。根靠近截止不等于多出一个可归一化的模式；在端点 $w=0$ 时，外层不再有非零衰减解。

## 13.3 靠近截止与厚板两个极限

以下公式把界面系数统一记成 $\gamma$：对 TE 取 $\gamma=1$，对 TM 取 $\gamma=\rho$。这仅是同一标量方程的记号，不是令 TE 波遇到无介电反差。固定 $\gamma>0$，以 $V$ 为无量纲参数比较。

**非零截止与基模的不同幂次。** 当 $j\ge1$、$c=j\pi/2$ 与 $V=c+s$、$s\downarrow0$ 时，
$$
w=\gamma c\,s+O(s^2),\qquad
a^2(\beta^2-k_2^2)=\gamma^2c^2s^2+O(s^3).
$$
基模 $j=0$ 在 $V\downarrow0$ 时满足
$$
w=\gamma V^2+O(V^4),\qquad
a^2(\beta^2-k_2^2)=\gamma^2V^4+O(V^6).
$$

**证明。** 对 $j\ge1$ 写 $u=c+\delta$，则 $0<\delta<s$。界面式给
$w=\gamma(c+\delta)\tan\delta=\gamma c\delta+O(\delta^2)$。
另一式给 $w^2=(s-\delta)(2c+s+\delta)$，因第二因子至少 $2c>0$，由 $w=O(s)$ 得 $s-\delta=O(s^2)$。代回并平方即得。对 $j=0$，因为 $0<u<V$，
$w=\gamma u\tan u=\gamma u^2+O(u^4)=O(V^2)$。于是 $u^2=V^2-w^2=V^2+O(V^4)$；再代回并平方。两处都用了 $w^2=a^2(\beta^2-k_2^2)$。

若保持 $a$ 固定，则第一种外层衰减长度按 $s^{-1}$ 发散，第二种按 $V^{-2}$ 发散。这个表述使用 $\beta^2-k_2^2$ 而非直接把 $k_2$ 当作不随频率改变的常数。

**固定阶的厚板极限。** 固定 $j$，置 $b=(j+1)\pi/2$。则当 $V\to\infty$ 时，
$$
V(b-u)\longrightarrow \gamma b .
$$

**证明。** 因 $u<b$，$w/V\to1$。若 $u$ 不趋近 $b$，存在子列使 $u$ 与右极点有固定距离，界面式的右边在该子列有界，与 $w\to\infty$ 矛盾。令 $\theta=b-u\to0^+$，则 $w=\gamma u\cot\theta$，故 $V\tan\theta=\gamma u V/w\to\gamma b$。最后用 $\theta/\tan\theta\to1$。

## 13.4 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 在 $\rho=1/4$ 的薄膜里取 TM 偶模 $u=\pi/4$。求 $w,V$，并比较同一薄膜同一频率下的基阶 TE 模。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 当 $V\downarrow\pi/2$ 时，对阶 $j=1$ 比较 TM 和 TE 的平方传播常数偏移及外层衰减长度。取 $\rho=1/4$。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 对 $\rho=1/4$ 的基阶 TM 模写出 $V\downarrow0$ 时 $w$、衰减长度、平方传播常数偏移的首项，并解释为什么不能套用非零截止的一次律。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 设 $\pi<V<3\pi/2$。写出按传播常数从大到小的所有 TE、TM 导模，并说明比较中何处用了 $\rho<1$。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 设 $\rho=2/3$，比较厚板基阶 TE、TM 的 $u$ 差。求 $\lim_{V\to\infty}V(u_{\mathrm{TM},0}-u_{\mathrm{TE},0})$。

</div>

[本章习题解答](SOLUTIONS.md#第十三章)
