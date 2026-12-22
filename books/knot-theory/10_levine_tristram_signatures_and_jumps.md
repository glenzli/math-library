# 第十章　沿单位圆读取 Levine–Tristram 签名

经典签名读出 $V+V^{\mathsf T}$ 的正负方向，可它只给一个数，不能告诉我们这种偏向从何时开始出现。第八章的 Alexander 多项式在单位圆上的根为这个问题提供了线索：在这些位置，某个与 Seifert 矩阵有关的形式可能突然多出零方向。把正推、负推乘上互为共轭的系数，就能沿单位圆连续得到一族 Hermitian 形式。我们先区分在哪些角度可以变号、哪些根一定造成变号，再算完整的一份属一曲面例子，看看只读 $-1$ 这个位置漏掉了什么。

## 10.1 两个方向用共轭系数配在一起

取单位复数 $\omega\ne1$。给定第七章的 Seifert 矩阵 $V$，定义
$$
H_V(\omega)=(1-\overline\omega)V+(1-\omega)V^{\mathsf T}.
\tag{10.1}
$$
两项交换并取共轭转置后和不变，所以 $H_V(\omega)$ 是 Hermitian 矩阵。其二次型 $x^*H_V(\omega)x$ 取实值；$x^*$ 表示共轭转置。用第九章同样的正负指标记法，在 $\mathbb C$ 上定义
$$
\sigma_K(\omega)=n_+(H_V(\omega))-n_-(H_V(\omega)),
\qquad
\eta_K(\omega)=\dim_{\mathbb C}\ker H_V(\omega).
\tag{10.2}
$$
第一个数是 **Levine–Tristram 签名**；第二个数记录零方向。本章在根处保留矩阵本身的读数，不先把邻近两侧的签名取平均。取 $\omega=-1$ 有 $H_V(-1)=2(V+V^{\mathsf T})$，所以此点的 $\sigma_K(-1)$ 回到第九章的 $\sigma(K)$，且 $\eta_K(-1)=0$。

**定理 10.1（换曲面不改变这两个读数）。** 对每个 $\omega\in S^1\setminus\{1\}$，式 (10.2) 是结的不变量。它们均在 $\omega\mapsto\overline\omega$、行进方向反向时不变。取镜像只把签名取负；作连通和时两个读数分别相加。此外
$$
|\sigma_K(\omega)|+\eta_K(\omega)\le 2g(K).
\tag{10.3}
$$

**证明。** Hermitian 谱定理给酉对角化，正、负指标仍分别是严格正定、严格负定的最大复子空间维数。证明和第九章的实情形相同，因而可逆的复合同 $H\mapsto U^*HU$ 保留这些指标。对 $V$ 作整基变换时，(10.1) 正按这一合同变换。剩下检查 (9.1) 的扩增。扩增后的 Hermitian 矩阵是
$$
\begin{pmatrix}
H_V(\omega) & w & 0\\
w^* & \alpha & \gamma\\
0&\overline\gamma & 0
\end{pmatrix},\qquad
\begin{aligned}
w&=(1-\overline\omega)u+(1-\omega)v,\\
\alpha&=|1-\omega|^2 c,\\
\gamma&=(1-\overline\omega)\epsilon+(1-\omega)(1-\epsilon).
\end{aligned}
\tag{10.4}
$$
$\alpha$ 是实数，$\gamma$ 在 $\omega\ne1$ 时非零。令 $(x,a,b)$ 为旧坐标与两条新增坐标，把 $b$ 换成 $b'=b+(w^*x+\alpha a/2)/\gamma$，则二次型变为
$$
x^*H_V(\omega)x+2\operatorname{Re}(\overline a\gamma b').
$$
新块的特征值为 $\pm|\gamma|$。所以旧块即使已经有零特征值，扩增也只添加一正一负，既不改签名，也不改零指标。用第九章引用的 $S$-等价定理即可换任何曲面。

$\omega$ 取共轭或 $V$ 取转置都会把 $H$ 换成 $\overline H$，其特征值不变：可以对每个特征向量取共轭，特征值实数。命题 9.3 的镜像矩阵是 $-V^{\mathsf T}$，故签名取负而核维数不变；连通和给块直和。最后在最小亏格的一张曲面上，$n_++n_-+\eta=2g(K)$，且 $|n_+-n_-|\le n_++n_-$，给出 (10.3)。

## 10.2 只有遇到根才可能跳，单根一定跳两格

单位圆上的公式 $(1-\overline\omega)\omega=\omega-1$ 恰好使两项能合在一起：
$$
H_V(\omega)=(1-\overline\omega)(V-\omega V^{\mathsf T}).
\tag{10.5}
$$
所以 $\omega\ne1$ 时，$H_V(\omega)$ 非奇异当且仅当 $\Delta_K(\omega)\ne0$。这个条件只告诉我们何处可能出现零方向，还没有说明零方向经过时改变了哪个符号。

**定理 10.2（弧段与跳跃）。** $\sigma_K(\omega)$ 在 $S^1\setminus(\{1\}\cup\{\Delta_K=0\})$ 的每个连通弧段上为常数，并在 $1$ 的两边邻近处为零。若 $\omega_0\ne1$ 是单位圆上的根，令 $\sigma_-,\sigma_+$ 分别为沿逆时针方向到达、离开 $\omega_0$ 时的邻近常数，则
$$
|\sigma_+-\sigma_-|\le 2\eta_K(\omega_0).
\tag{10.6}
$$
若 $\omega_0$ 为单根，则 $\eta_K(\omega_0)=1$，两侧相差恰为 $2$（有正负方向之别），且根处的签名是两侧的平均。

**证明。** 若某点的正特征空间非空，其单位球面上的二次型最小值大于零；矩阵略微变化后在这片空间上仍为正。负特征空间也如此。无零方向时，两者维数之和已等于全空间维数，故邻近点的正负指标不能改变。若有零方向，设该点的二次型有 $p$ 正、$q$ 负、$h$ 零方向。邻近非根处至少有 $p$ 正、$q$ 负方向，所以至多剩 $h$ 个能在正负间转移。每转移一个对签名影响 $2$，得到 (10.6)。

再看 $\omega=1$ 附近。从 $\omega=e^{i\theta}$ 和 $\theta>0$ 出发，
$$
\lim_{\theta\downarrow0}\frac{H_V(e^{i\theta})}{\theta}
=i(V-V^{\mathsf T}).
$$
右边非奇异，由 (7.4) 可知；又因 $V$ 是实矩阵，对任一特征向量取共轭，会把其特征值 $\lambda$ 变成 $-\lambda$。正负指标相等。非奇异形式的惯性已知在邻域稳定，且乘上正的 $\theta$ 不改变符号，故签名在 $1$ 的逆时针邻近侧为零。另一侧由共轭对称性得到。因此签名可在 $1$ 取值零而连续延伸；这里不在 $1$ 定义 $\eta$，因为直接代入的零矩阵维数随曲面而变。

最后，设 $\omega_0=e^{i\theta_0}$ 为单根。由 (10.5)，$\det H_V(e^{i\theta})$ 在 $\theta_0$ 处的一阶导数非零：其中 $(1-\overline\omega)^{2g}\omega^g$ 在该点非零，而 $\Delta_K$ 的一阶导数非零，沿单位圆参数的导数再乘 $i\omega_0\ne0$。这个行列式是实值函数，因而在根的两侧异号。若矩阵的零空间维数至少为二，它的所有余子式都为零，行列式的一阶导数也会是零（按矩阵条目求导）。故仅有一个零方向。两侧非根处除已有的 $p$ 正、$q$ 负之外各剩一个方向；行列式异号强迫这一个方向分别取正和负。两侧签名便是 $p-q+1$ 与 $p-q-1$，根处恰是 $p-q$。

## 10.3 属一时可以准确画出阶梯

设属一基下 $V=\begin{pmatrix}a&k\\k-1&b\end{pmatrix}$，记 $d=\det V=ab-k(k-1)$，并写 $\rho=|1-\omega|^2=2-2\cos\theta$。直接计算 $D_V(t)=d(1-t)^2+t$；再用 (10.5) 以及 $(1-\overline\omega)^2\omega=-\rho$，得到
$$
\det H_V(\omega)=\rho(d\rho-1),\qquad
\operatorname{tr}H_V(\omega)=\rho(a+b).
\tag{10.7}
$$
因为 $\rho>0$，若 $d\rho<1$ 就是一正一负，签名为零。若 $d\rho>1$，两根同号，其符号是迹的符号，签名为 $2\operatorname{sgn}(a+b)$。若 $d\rho=1$，则 $d$ 为正整数，所以 $ab=d+k(k-1)>0$，$a+b\ne0$；签名为 $\operatorname{sgn}(a+b)$，零指标恰为 $1$。当 $d\rho\ne1$，零指标是 $0$。于是这一整族的形状由一个阈值和迹的符号就能描述，不必在许多角度数值求谱。

**例题 10.3（三叶结在何处转成负定）。** 计算例题 9.5 中 $T$ 的签名在一圈上的值。

**解。** 这里 $d=1$ 且 $a+b=-2$，阈值是 $\rho=1$，即 $\cos\theta=1/2$。在 $\pi/3<\theta<5\pi/3$ 内，按 (10.7) 有 $\sigma_T(e^{i\theta})=-2$ 且 $\eta_T(e^{i\theta})=0$；两个端点的签名为 $-1$，零指标为 $1$；余下的开弧签名与零指标都为 $0$（不含 $1$）。两个根就是上一章 $t^{-1}-1+t$ 的根，从中也能核对它们各只给一个零方向。镜像的整条阶梯取负，根的位置不变。

关于根处直接定义的签名与取两侧平均的定义，还可参看 [Anthony Conway, *The Levine–Tristram signature: a survey*, §2](https://www.unige.ch/math/folks/conway/articles/LevineTristramSurvey.pdf)。两种定义在单根处相等是定理 10.2 的结论，不能把这个等式当作处理任意多重根的起点。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 对 $V=\begin{pmatrix}2&1\\0&1\end{pmatrix}$，写出 $H_V(i)$ 的每一个条目。由迹和行列式求签名、零指标，并解释为何换 $-i$ 不必重做特征值计算。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 对 $V=\begin{pmatrix}2&1\\0&-1\end{pmatrix}$，找出 $D_V(t)$ 的两个根。不用把根代回矩阵，就证明 $\sigma(\omega)$ 在 $S^1\setminus\{1\}$ 上恒为零；再用式 (10.7) 独立核对。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 取练习 10.1 的矩阵。写出上半个单位圆的一处阈值和越过它的跳跃方向，列出一整圈的签名和零指标对应区间，并用行列式的角度导数证明两处根都是单根。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 设 $K$ 有 Seifert 矩阵 $\begin{pmatrix}2&1\\0&1\end{pmatrix}$。比较 $K$ 与例题 10.3 的 $T^{\rm mir}$：两者的经典签名是否相同？若选单位复数满足 $\operatorname{Re}\omega=5/8$，它们在此处的签名能否区分两者？

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $J=T\#T^{\rm mir}$。求其归一化 Alexander 多项式，并在一整圈上描述 $\sigma_J,\eta_J$（仍排除 $1$）。用这个例子说明「是单位圆上的根」和「一定发生签名跳跃」之间少了什么条件。

</div>
