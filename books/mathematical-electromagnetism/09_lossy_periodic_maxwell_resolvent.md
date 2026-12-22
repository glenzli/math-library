# 第九章　把电流按一个频率驱动，什么时候场有唯一响应

即使方程的瞬时推进明确，指定一个振荡电流时也不一定有唯一的同频场：正好撞到无损空间的自然频率，会使代数分母为零。导电损耗给分母添上一个有符号的虚部。下面把这种单个 Fourier 模态的直觉推广到位置相关材料，用一个变分估计回答「给定电流，能否构造唯一的同频响应」。

## 9.1 先消去磁场，但不要预设电场无散

在 $\mathbb T^3=(\mathbb R/2\pi\mathbb Z)^3$ 上取有界可测的实标量 $\mu,\varepsilon$，均有正下界；$\sigma\ge0$ 有界。以下 $E,H,J$ 表示复振幅，物理实场取乘 $e^{-i\omega t}$ 后的实部，$\omega>0$。由 (8.1)，
$$
-i\omega\varepsilon E=\nabla\times H-\sigma E-J,\qquad
\nabla\times E=i\omega\mu H.
$$
因此 $H=(i\omega)^{-1}\mu^{-1}\nabla\times E$；代入第一式，得
$$
\nabla\times(\mu^{-1}\nabla\times E)-\omega^2\varepsilon E-i\omega\sigma E
=i\omega J .
\tag{9.1}
$$
即使 $\varepsilon$ 是常数，也不先假设 $E$ 横向：若源有非零散度，电荷可能随频率振荡。由两个一阶方程取散度，得到 $\nabla\cdot(\mu H)=0$ 与 $-i\omega\rho+\nabla\cdot(\sigma E+J)=0$，其中 $\rho=\nabla\cdot(\varepsilon E)$。这与前一章电荷连续性一致。

## 9.2 同时控制场和旋度的变分方法

定义复 Hilbert 空间
$$
\mathcal V=H(\mathrm{curl};\mathbb T^3)
=\{E\in L^2(\mathbb T^3;\mathbb C^3):\nabla\times E\in L^2\},
\qquad
\|E\|_{\mathcal V}^2=\|E\|_2^2+\|\nabla\times E\|_2^2 .
$$
旋度按分布理解。完备性来自 $L^2$ 收敛会给出分布收敛，故场及旋度的两份 $L^2$ 极限仍满足旋度关系。三角多项式在其中稠密，因为傅里叶截断同时截掉两个平方可和的尾部。记
$$
a(E,F)=\int_{\mathbb T^3}\Bigl(\mu^{-1}(\nabla\times E)\cdot
      \overline{\nabla\times F}-(\omega^2\varepsilon+i\omega\sigma)E\cdot\overline F\Bigr)\,dx .
$$
周期积分分部不留边界项，所以 (9.1) 的变分形式为 $a(E,F)=i\omega\int J\cdot\overline F$ 对一切 $F\in\mathcal V$ 成立。反向先测试光滑场，得到同一分布方程；再用 $H$ 的定义可见 $\nabla\times H\in L^2$，故所得 $E,H$ 都在 $\mathcal V$ 中并满足两条一阶方程。

**定理 9.1（统一正损耗下的存在唯一）。** 若 $\sigma\ge\sigma_*>0$、$J\in L^2$，则以上变分问题对每个 $\omega>0$ 有唯一 $E\in\mathcal V$。它满足
$$
\|E\|_2\le\sigma_*^{-1}\|J\|_2 .
\tag{9.2}
$$

**证明。** 形式连续；它的实部本身却不是正的，因为 (9.1) 中有 $-\omega^2\varepsilon$。令 $\theta\in(0,\pi/2)$ 满足 $\tan\theta>\omega\varepsilon_{\max}/\sigma_*$，其中 $\varepsilon_{\max}$ 是 $\varepsilon$ 的本质上界。将形式和右侧同乘 $e^{i\theta}$，实部下界为
$$
\operatorname{Re}(e^{i\theta}a(E,E))
\ge
\frac{\cos\theta}{\mu_{\max}}\|\nabla\times E\|_2^2
+\bigl(\omega\sigma_*\sin\theta-\omega^2\varepsilon_{\max}\cos\theta\bigr)\|E\|_2^2 .
$$
两个系数都严格正，复数版 Lax–Milgram 定理给出唯一解。再对原方程取 $F=E$ 及虚部，
$$
\int\sigma|E|^2=-\operatorname{Re}\int J\cdot\overline E .
\tag{9.3}
$$
右端至多 $\|J\|_2\|E\|_2$，若 $E\ne0$ 则除以 $\|E\|_2$ 即得 (9.2)，$E=0$ 时结论显然。式 (9.3) 也是周期区域的同频能量账：两边乘 $1/2$，分别是平均导电损失和由外加电流给场的平均功率。

这次旋转的是复方程的整体，不改变解；目的是让原本分别在实部、虚部的两种控制同时出现在一个正的实部里。更一般的 Maxwell 变分空间与数值方法可参照 [Monk 的教材](https://doi.org/10.1093/acprof:oso/9780198508885.001.0001)。

## 9.3 均匀材料中，为什么只有横向部分会撞到这类共振

若所有材料系数是常数，在非零傅里叶波数 $k$ 处分解 $E_k=E_{k,\perp}+E_{k,\parallel}$，分别垂直和平行于 $k$。旋度平方的符号是 $|k|^2I-kk^{\mathsf T}$，所以两个响应为
$$
\begin{aligned}
(\mu^{-1}|k|^2-\omega^2\varepsilon-i\omega\sigma)E_{k,\perp}&=i\omega J_{k,\perp},\\
(-\omega^2\varepsilon-i\omega\sigma)E_{k,\parallel}&=i\omega J_{k,\parallel}.
\end{aligned}
\tag{9.4}
$$
在 $k=0$ 时旋度为零，应直接采用第二个系数作用在整个向量上，不需要给零向量指定一个方向。若 $\sigma=0$，在 $\omega=|k|/\sqrt{\varepsilon\mu}$ 处，横向分母消失：零源时可加上非零自由模态；给该波数一个非零横向驱动，则代数等式不相容。正损耗去掉了这个零，但同频响应的大小仍可随损耗趋零变得很大。因此定理 9.1 的强制性条件和 (9.2) 的损耗依赖不是无关紧要的附注。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 在定理 9.1 中，显式取 $\tan\theta=2\omega\varepsilon_{\max}/\sigma_*$。给出旋转形式对 $\|E\|_{\mathcal V}^2$ 的一个正的强制常数。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 令 $\varepsilon=\mu=1,\sigma>0,\omega=2$，$J=J_0e_1e^{2ix_3}$。求这个恰遇无损横向频率时的 $E,H$，观察 $\sigma$ 趋零时的幅度。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在均匀材料中取 $J=\nabla f$，其中 $f$ 光滑周期。求一个响应 $E,H$、相应的 $\rho$，并在电荷连续方程中核对。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对 $\varepsilon=\mu=1,\sigma=0,\omega=1$，给出一个非零零源解；然后给出一份与其同波数的驱动，证明指定驱动时无同频弱解。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 直接将前一章的局部能量式在周期区域和一个时间周期内平均，恢复 (9.3)。用练习 9.2 的实例核对损失和输入功率的具体等式。

</div>
