# 第三十五章　各向异性周长多出来的部分，怎样约束轮廓的偏差

等周不等式可以告诉我们哪张轮廓最省周长，却未必能回答另一件事：一个几乎达到下界的轮廓，是否真离最优轮廓很近？上一章用支撑函数把面积和加权周长写在同一张角度表上。本章将常数项、平移项和高频项分开，看清亏量是怎样扣掉平移和缩放后，仍能压住整个轮廓的偏差。

## 35.1 一张表里的面积与混合面积

沿用[支撑函数与 Wulff 周长](34_minkowski_perimeter_and_wulff_curvature.md)，令 $\varphi$ 为 Wulff 体的正支撑函数，$h$ 为光滑正曲率凸体的支撑函数。记
$$
\mathcal B(f,g)=\frac12\int_0^{2\pi}(fg-f'g')\,d\theta .
$$
由分部积分，$A=\mathcal B(h,h)$、$A_W=\mathcal B(\varphi,\varphi)>0$、$P_\varphi=2\mathcal B(h,\varphi)>0$。一次谐波在 $\mathcal B$ 中与任何函数配对都为零，正好对应平移。对于只有次数至少二的函数，定义能量内积
$$
E(f,g)=\frac12\int_0^{2\pi}(f'g'-fg)\,d\theta.
$$
它为正定，因为在频率 $k\ge2$ 上权重为 $k^2-1>0$。设 $f_0$ 为均值，$f_-$ 表示只留次数至少二的部分，则
$$
\mathcal B(f,g)=\pi f_0g_0-E(f_-,g_-).
\tag{35.1}
$$
因此这里不是普通的正定内积：只有常数方向为正，一次项完全不计，高次项带负号。

## 35.2 选择同周长的缩放，亏量变成平方控制

令
$$
\lambda=\frac{P_\varphi}{2A_W},\qquad
q^2=\frac{E(\varphi_-,\varphi_-)}{\pi\varphi_0^2}
=1-\frac{A_W}{\pi\varphi_0^2}\in[0,1).
$$
前者让 $\lambda W$ 的各向异性周长恰等于 $P_\varphi$。从 $h-\lambda\varphi$ 中减掉其一次谐波 $\ell(\theta)=a\cos\theta+b\sin\theta$，得到 $g$。这样比较的是 $K$ 与平移后的 $\lambda W$ 有多接近。由配对式 $\mathcal B(g,\varphi)=0$，可得
$$
\pi g_0^2\le q^2 E(g_-,g_-).
\tag{35.2}
$$
因为 (35.1) 给 $\pi g_0\varphi_0=E(g_-,\varphi_-)$，再用能量内积的 Cauchy–Schwarz 不等式即可。

**定理 35.1（各向异性等周亏量）。** 定义 $\Delta=P_\varphi^2-4AA_W$。则
$$
\Delta=4A_W\bigl(E(g_-,g_-)-\pi g_0^2\bigr),\qquad
4A_W(1-q^2)E(g_-,g_-)\le\Delta\le4A_W E(g_-,g_-).
\tag{35.3}
$$
所以 $\Delta\ge0$，等号成立恰当 $K$ 是 $W$ 的平移和正位似。

**证明。** 写 $h=\lambda\varphi+\ell+g$，展开 $\mathcal B(h,h)$。所有含一次项的配对都为零，且 $\mathcal B(g,\varphi)=0$，所以 $A=\lambda^2A_W+\mathcal B(g,g)$。代入 $P_\varphi=2\lambda A_W$ 并用 (35.1)，得到 (35.3) 中的等式。上下界来自 (35.2) 与 $g_0^2\ge0$。因 $q^2<1$，零亏量迫使 $g_-=0$；再由 (35.2) 得 $g_0=0$。$g$ 已无一次项，故 $g=0$。反向显然成立。

## 35.3 从能量控制到支撑函数距离

以 $\|g\|_{H^1}^2=\int_0^{2\pi}(g^2+g'^2)$ 归一。对 $k\ge2$，
$(k^2+1)/(k^2-1)\le5/3$，因此高次项的 $H^1$ 范数平方至多 $\frac{10}{3}E(g_-,g_-)$。加上常数项 $2\pi g_0^2$ 并用 (35.2)，可得
$$
\|g\|_{H^1}^2
\le\left(\tfrac{10}{3}+2q^2\right)
\frac{\Delta}{4A_W(1-q^2)}.
\tag{35.4}
$$
若要比较两张凸轮廓在平面里的位置，可以再用圆周上的一维估计 $\|g\|_\infty\le |g_0|+\sqrt{2\pi}\|g'\|_2$；证明是从某个取均值的点起，沿一段弧积分导数。凸体间的 Hausdorff 距离等于支撑函数的最大绝对差：含在另一凸体的 $r$ 邻域里，等价于支撑函数逐方向不超过对方加 $r$，两次包含条件合并就是这个结论。因此 (35.4) 给出 $K$ 到平移的同周长 Wulff 体的 $O_\varphi(\sqrt\Delta)$ 距离估计。这里比较的缩放由周长配平，不是预先固定等面积缩放；平移项也须明确扣去。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 取 $\varphi=1$。若 $h=h_0+a\cos\theta+b\sin\theta+\sum_{k\ge2}(c_k\cos k\theta+d_k\sin k\theta)$，写出欧氏等周亏量 $P^2-4\pi A$ 的 Fourier 级数和。哪一类形变不受罚？

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 若 $\varphi$ 在频率 $k\ge2$ 的两个系数均为零，取 $h=\varphi+t\cos k\theta$（$t$ 足够小）。计算 $\lambda$ 与 $\Delta$，核对其中 $k$ 的权重。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 设 $\varphi_-\ne0$。找一个实际光滑凸体的支撑函数族，使 (35.3) 的下界取等号，而不只是写一个代数上可能的 $g$。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 给出由 (35.4) 导出的显式 $\|g\|_\infty$ 上界。用支撑函数解释为什么它确实是一个 Hausdorff 距离上界。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 设 $\varphi$ 是 $\pi$ 周期的支撑函数，有正曲率半径。令 $h=2\varphi+a\cos\theta+b\sin\theta+t\cos3\theta$，其中 $t$ 足够小。求配平的 Wulff 体、亏量和实际支撑距离，并比较后两者的幂次。

</div>
