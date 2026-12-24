# 第六十二章　同一个复格为什么有无穷多个参数表示

前几章将复平面的二维格写为 $\Lambda_\tau=\mathbb Z+\tau\mathbb Z$（$\operatorname{Im}\tau>0$），并按照该格的基本周期构造 Weierstrass 函数和 Jacobi theta 函数。但格本身不附带某一固定的基底：用其中任意两个适当的线性独立格向量重新取基，得到的仍可能是同一个格。如果另外允许将整个格乘以非零复数，那么平移前后的几何相似形也应当视为一样。如何在上半平面中识别这些重复的参数，并为每个相似类找到一个有意义的代表？本章从整数换基矩阵推导模变换及其基本域，再从绝对收敛的格点和构造带权变换函数。我们只研究复格的纯解析与几何分类，后续可与模形式的其他代数与数论课程对照。

## 62.1 格的换基给出分式线性变换

记 $\mathbb H$ 为上半平面。两个归一格 $\Lambda_\tau,\Lambda_{\tau'}$ 称为相似，如果存在 $u\in\mathbb C\setminus\{0\}$ 使 $\Lambda_{\tau'}=u\Lambda_\tau$；乘以复数包含平面上的旋转和统一伸缩，且保持定向。对整数矩阵
$$
 \gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad ad-bc=1,
$$
定义其在 $\mathbb H$ 的作用为
$$
 \gamma\tau=\frac{a\tau+b}{c\tau+d}.
$$

**命题 62.1（相似等价与模群轨道）。** $\Lambda_{\tau'}$ 与 $\Lambda_\tau$ 相似当且仅当 $\tau'=\gamma\tau$，其中 $\gamma\in SL_2(\mathbb Z)$。此时
$$
 (c\tau+d)\Lambda_{\gamma\tau}=\Lambda_\tau,\qquad
 \operatorname{Im}(\gamma\tau)
       =\frac{\operatorname{Im}\tau}{|c\tau+d|^2}.
$$

**证明。** 若 $\tau'=\gamma\tau$，则乘以 $c\tau+d$ 后，新格的两个基元成为 $c\tau+d$ 与 $a\tau+b$。它们在原格基底 $(1,\tau)$ 中的整数换基矩阵为 $\begin{pmatrix}d&b\\c&a\end{pmatrix}$，行列式为一，故该矩阵的逆仍为整数矩阵，两个格相同。对分式作共轭有理化，并用 $ad-bc=1$，直接得到虚部公式，特别地模变换保持上半平面。

反过来，如果 $\Lambda_{\tau'}=u\Lambda_\tau$，令 $v=u^{-1}$，则 $v$ 和 $v\tau'$ 是 $\Lambda_\tau$ 的一组基底。存在整数 $a,b,c,d$，使 $v=c\tau+d$、$v\tau'=a\tau+b$。整数换基矩阵可逆且逆为整数矩阵，所以行列式为正负一。由于两组基底在实平面上都取正向（$\operatorname{Im}\tau,\operatorname{Im}\tau'>0$，且乘 $v$ 保持定向），行列式实际为正一。因此对应矩阵 $\gamma\in SL_2(\mathbb Z)$，而取比即得 $\tau'=\gamma\tau$。

矩阵 $\gamma$ 与其负值 $-\gamma$ 在 $\mathbb H$ 上给同一分式线性变换。因此真正作用的群可以视为 $SL_2(\mathbb Z)/\{I,-I\}$。这不妨碍使用带符号矩阵作代数运算；在涉及特定幂次的变换因子时则应明确选择的权。

## 62.2 每个相似类都能在标准基本域找到代表

定义闭基本域（在上半平面中相对闭）
$$
 \mathcal F=\{\tau=x+iy\in\mathbb H:
              -1/2\le x\le1/2,\ |\tau|\ge1\}.
$$
其严格内部 $\mathcal F^\circ$ 来自三个不等式均严格。我们将证明该区域内可找到每一个轨道的代表，且不同内部点不会代表同一个轨道。

**定理 62.2（基本域的存在性及内部唯一性）。** 对每个 $\tau\in\mathbb H$，存在 $\gamma\in SL_2(\mathbb Z)$ 使 $\gamma\tau\in\mathcal F$。若 $\tau,\tau'\in\mathcal F^\circ$ 且 $\tau'=\gamma\tau$，则 $\tau'=\tau$（实际 $\gamma=\pm I$）。

**证明。** 固定 $\tau$。在所有整数互素对 $(c,d)$ 中，选出一个使 $|c\tau+d|$ 最小的对。因为格的离散性，所有给定半径内的候选向量只有有限个，且 $(c,d)=(0,1)$ 给一个非零候选值一，故存在这样的最小值且非零。由 Bezout 等式可以把这组 $(c,d)$ 补成 $SL_2(\mathbb Z)$ 矩阵。虚部公式表明得到的轨道点 $\tau_0$ 在整个轨道中虚部最大。

将 $\tau_0$ 加整数使其实部落在 $[-1/2,1/2]$，所得 $\tau_1$ 仍有最大的虚部。如果 $|\tau_1|<1$，则用矩阵 $\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 作用，$-1/\tau_1$ 的虚部变成 $\operatorname{Im}\tau_1/|\tau_1|^2>\operatorname{Im}\tau_1$，与最大性矛盾。所以 $|\tau_1|\ge1$，即 $\tau_1\in\mathcal F$。

为证内部唯一性，注意对 $\tau\in\mathcal F^\circ$，有 $\operatorname{Im}\tau>\sqrt3/2$。若整数 $c\ne0$，则
$$
 |c\tau+d|>1 .
$$
事实上当 $|c|\ge2$，因为 $|c\tau+d|\ge |c|\operatorname{Im}\tau$ 已够；当 $|c|=1$ 时，若 $d=0$，由 $|\tau|>1$ 即得；若 $d\ne0$，则 $|\operatorname{Re}(c\tau+d)|>1/2$ 与 $|\operatorname{Im}(c\tau+d)|>\sqrt3/2$ 共同给模严格大于一。此时虚部公式显示 $\operatorname{Im}(\gamma\tau)<\operatorname{Im}\tau$。逆矩阵的下方左元素为 $-c$，也非零。若 $\gamma\tau=\tau'$ 同样在严格内部，对逆作用使用同一结论却会得到 $\operatorname{Im}\tau<\operatorname{Im}\tau'$，矛盾。因此必须 $c=0$，行列式条件给 $a=d=\pm1$，作用为整数平移。两个实部均在开放区间 $(-1/2,1/2)$ 中时只能作零平移，即 $\gamma=\pm I$、$\tau'=\tau$。

在基本域边界上还会有重复代表。例如 $\tau=-1/2+iy$ 与 $\tau+1$ 位于两条竖直边，单位圆弧上的 $\tau$ 与 $-1/\tau$ 也可能同时位于闭基本域。这里的内部唯一性并不排除这些边界识别；后面证明不变量的完整性时不需要预先分析每条边界的精细同一关系。

## 62.3 借格点和建立权变换函数

对于偶整数 $k\ge4$，定义 Eisenstein 格点级数
$$
 G_k(\tau)=\sum_{(m,n)\in\mathbb Z^2\setminus\{(0,0)\}}
                   (m+n\tau)^{-k}.
$$
前面 Weierstrass 椭圆函数中的不变量就是 $g_2(\Lambda_\tau)=60G_4(\tau)$ 与 $g_3(\Lambda_\tau)=140G_6(\tau)$。

**命题 62.3（Eisenstein 格点和的权变换）。** $G_k$ 在上半平面全纯，并且
$$
 G_k(\gamma\tau)=(c\tau+d)^k G_k(\tau)
 \qquad(\gamma\in SL_2(\mathbb Z)).
$$

**证明。** 对 $\tau$ 在上半平面的任意紧子集，映射 $(m,n)\mapsto m+n\tau$ 作为实线性同构的最小伸缩因子具有统一正下界。于是存在 $C>0$ 使每项的模不超过 $C(m^2+n^2)^{-k/2}$，而该二重和在 $k>2$ 时收敛，故级数正规收敛并定义全纯函数。由命题 62.1，格 $\Lambda_{\gamma\tau}$ 乘以 $c\tau+d$ 后恰为原格；在绝对收敛的级数中重新按格点编号，
$$
 G_k(\gamma\tau)=
 \sum_{\omega\in\Lambda_{\gamma\tau}\setminus\{0\}}\omega^{-k}
 =(c\tau+d)^k
       \sum_{w\in\Lambda_\tau\setminus\{0\}}w^{-k}.
$$
即得权变换式。

这种带 $(c\tau+d)^k$ 的规则称为权 $k$ 的模变换律。通常定义 $SL_2(\mathbb Z)$ 的全纯模形式时，还要求在无穷远尖点处全纯，即周期一给出的 Fourier 参数展开没有负幂。本章目前证明了 Eisenstein 级数的全纯性和权变换，下一章会直接求其 Fourier 展开以核对最后的尖点条件。

定义格判别式函数
$$
 D(\tau)=g_2(\Lambda_\tau)^3-27 g_3(\Lambda_\tau)^2.
$$
由定理 58.4，它在整个上半平面不为零；由权变换的结果，它具有权十二。于是可以构造一个没有权变换因子的全纯函数
$$
 j(\tau)=1728\,\frac{g_2(\Lambda_\tau)^3}{D(\tau)} .
$$
这是因为分子与分母具有相同的权十二，从而 $j(\gamma\tau)=j(\tau)$。常数 $1728$ 是常用规范，有的资料把 $j/1728$ 记为 $J$；等价关系本身不受这个非零倍数影响。

## 62.4 两个特别对称的格

通过某些格的不变性，可以不计算无穷和就得到其中一个格不变量恰为零。

**命题 62.4（方格、六角格与特殊不变量）。** 设 $\rho=e^{2\pi i/3}=(-1+i\sqrt3)/2$，则
$$
 G_6(i)=0,\quad G_4(i)\ne0,\quad j(i)=1728;
 \qquad
 G_4(\rho)=0,\quad G_6(\rho)\ne0,\quad j(\rho)=0 .
$$

**证明。** 取模变换 $i\mapsto-1/i=i$，其权因子为 $i^k$。对 $k=6$，有 $i^6=-1$，所以权变换给 $G_6(i)=-G_6(i)$，即零。若 $G_4(i)$ 也为零，格判别式便为零，与定理 58.4 矛盾，故不为零。代入 $j$ 即得 $1728$。

再取 $\tau\mapsto-1/(\tau+1)$，它固定 $\rho$，因为 $\rho^2+\rho+1=0$。权因子为 $(\rho+1)^k$，而 $\rho+1=e^{\pi i/3}$。对于 $k=4$，其四次方不等于一，因此 $G_4(\rho)=0$。格判别式不为零又说明 $G_6(\rho)\ne0$，故 $j(\rho)=0$。这些特殊值反映了格具有的额外旋转对称性，无需求出两个格点和的绝对数值。

从上述推导可以看出，模不变量的数值首先来自相似格的换基结构，而不仅仅是某个特殊函数的孤立计算结果。下一章将证明 $j$ 的完整性：不仅同一轨道的参数具有相同的 $j$，不同的轨道必有不同的 $j$，并且每个复值都可以由某个格取得。

参考：NIST [DLMF 第 23.15 节](https://dlmf.nist.gov/23.15) 的模函数定义以及[第 23.18 节](https://dlmf.nist.gov/23.18) 的模变换关系。这里使用经典的 $j=1728g_2^3/(g_2^3-27g_3^2)$ 规范。

## 习题

<div data-mb-exercise="ch62-ex01">

**62.1　模变换的虚部。** 取 $\tau=2i$、$\gamma=\begin{pmatrix}1&0\\1&1\end{pmatrix}$。计算 $\gamma\tau$ 及其虚部，并验证命题 62.1 的虚部公式。

</div>

<div data-mb-exercise="ch62-ex02">

**62.2　手工约化一个参数。** 取 $\tau=7/4+i/4$。先作整数平移，再用 $\tau\mapsto-1/\tau$，最后按需要作整数平移，将其化到 $\mathcal F$。写出每步中的虚部变化。

</div>

<div data-mb-exercise="ch62-ex03">

**62.3　基本域的边界并非唯一代表。** 取 $\tau=-1/2+2i$ 与 $\tau'=1/2+2i$。证明它们同时位于 $\mathcal F$，且代表相似格；解释为何不违反定理 62.2 的内部唯一性。

</div>

<div data-mb-exercise="ch62-ex04">

**62.4　旋转固定点强迫权函数为零。** 假设全纯函数 $f$ 满足权 $k$ 的模变换式。证明若 $i^k\ne1$ 则 $f(i)=0$，若 $(\rho+1)^k\ne1$ 则 $f(\rho)=0$。据此讨论 $k=4,6,12$ 三种权的强制零点。

</div>

<div data-mb-exercise="ch62-ex05">

**62.5　判别式的非零与不变性。** 从 $G_4,G_6$ 的变换规律证明 $D(\gamma\tau)=(c\tau+d)^{12}D(\tau)$。然后验证 $j$ 不变，并说明该公式为何在上半平面不会因分母为零而失效。

</div>

[本章习题解答](SOLUTIONS.md#第六十二章)
