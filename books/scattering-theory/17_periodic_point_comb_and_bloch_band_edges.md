# 第十七章　点阵不再有尽头，同一个半迹怎样画出允许能带

把点相互作用等距排开，先放有限多个，我们还能从一边送入自由波、在另一边量透射。若点阵铺满整条直线，就没有两侧的自由区，上一章的透射率不能照搬。现在可问另一件事：有没有波形过一个周期只改相位，以至于向左右延伸都不发散？这条要求把允许的能量变成一段一段的区间。用一个只含自由段和一个点跳跃的胞元，可以把每一段的两端都定位下来。

## 17.1 一个周期只传播一次，再折一下斜率

在每个 $ja$（$j\in\mathbb Z$）放同样的排斥点相互作用，间距 $a>0$，强度 $\lambda>0$。波函数在每个点连续，向右越过该点时，导数增加 $\lambda\psi(ja)$。点与点之间为自由方程，本文采用第三章的无量纲单位。对 $E=k^2>0$，从一个点右侧到下一个点右侧的转移为
$$
 P(k)=J_\lambda F_k(a),\qquad
 J_\lambda=\begin{pmatrix}1&0\\\lambda&1\end{pmatrix},\qquad
 F_k(a)=\begin{pmatrix}\cos(ka)&\sin(ka)/k\\
                 -k\sin(ka)&\cos(ka)\end{pmatrix}.
$$
问的是右侧到右侧，所以先乘自由传播 $F_k(a)$，再乘接点的斜率跳跃 $J_\lambda$。两矩阵的行列式均为 $1$。展开相乘后，半迹为
$$
 \Delta(k)=\cos(ka)+\frac{\lambda}{2k}\sin(ka).
 \tag{17.1}
$$
这是周期晶格的一个点势模型；更一般的周期晶格势可参看 [Kronig 与 Penney 的原论文](https://doi.org/10.1098/rspa.1931.0019)。

## 17.2 半迹限定能够穿过所有格点的相位

**命题 17.1（有界 Bloch 波的判据）。** 对正能量 $E=k^2$，存在非零解和实相位 $\theta$ 满足 $\psi(x+a)=e^{i\theta}\psi(x)$，当且仅当 $|\Delta(k)|\le1$；相位满足 $\cos\theta=\Delta(k)$。这个条件也等价于整条直线上存在非零有界解。

**证明。** 若波形平移一个周期只乘 $\rho=e^{i\theta}$，右侧边界的数据也只乘 $\rho$，即 $P(k)$ 有特征值 $\rho$。反过来，从相应的非零特征向量出发，按自由传播和点跳跃唯一延拓；周期性和唯一性使平移波等于 $\rho$ 倍的原波。由 $\det P(k)=1$，特征方程为
$$
 \rho^2-2\Delta(k)\rho+1=0.
$$
有模为 $1$ 的根恰当 $|\Delta|\le1$，此时 $\rho+\rho^{-1}=2\cos\theta$。具有单位模乘子的解在每个周期保持同一模，因而整线有界。

若 $|\Delta|>1$，有两个互异实特征值，一大一小（按模）。任一非零初值沿 $P(k)^j$ 的迭代，至少在 $j\to+\infty$ 或 $j\to-\infty$ 中一侧不有界。为排除“导数发散、但函数一直有界”的可能，固定 $s\in(0,a)$ 使 $\sin(ks)\ne0$，用自由解
$$
 \psi(ja+s)=\cos(ks)\psi(ja)+\frac{\sin(ks)}{k}\psi'(ja^+)
$$
表达导数。如果函数全线有界，右侧格点数据也应全有界，矛盾。$|\Delta|=1$ 时仍至少有一条特征向量直线，不要求 $P(k)$ 可以对角化。

以下把这些存在有界 Bloch 解的能量区间称为**允许带**，把之间没有有界解的开区间称为**带隙**。这里的证明基于匹配方程，不以已经建立无限线自伴算子的完整谱分解为前提。

## 17.3 每个区间的带边都可用单调方程决定

改用无量纲变量
$$
 x=ka,\qquad \eta=\lambda a/2,\qquad
 \Delta=\cos x+\frac{\eta}{x}\sin x .
$$
把第 $n$ 个周期内的正波数写成 $x=n\pi+t$，$n\ge0$、$0<t<\pi$。此时
$$
 (-1)^n\Delta=\cos t+\frac{\eta}{n\pi+t}\sin t > -1,
$$
且
$$
 (-1)^n\Delta-1
 =\sin t\left(\frac{\eta}{n\pi+t}-\tan(t/2)\right).
 \tag{17.2}
$$

**定理 17.2（排斥点阵的明确带边）。** 定义 $d_n\in(0,\pi)$ 为
$$
 (n\pi+d_n)\tan(d_n/2)=\eta
 \tag{17.3}
$$
的唯一根。正能量的允许带，在变量 $x$ 中为所有闭区间
$$
 [\,n\pi+d_n,\ (n+1)\pi\,],\qquad n=0,1,2,\ldots .
 \tag{17.4}
$$
没有非正能量的全线有界非零解。正能量的每一个带边只给一维有界解空间（以复数作系数）。

**证明。** $(n\pi+t)\tan(t/2)$ 在 $(0,\pi)$ 严格增加，左端极限零，右端极限无穷，因此 (17.3) 确有唯一根。由 (17.2)，在 $0<t<d_n$ 有 $|\Delta|>1$，在 $d_n<t<\pi$ 有 $|\Delta|<1$，等号在 $t=d_n$。对 $n\ge1$ 的 $x=n\pi$，半迹等于 $(-1)^n$，故也是前一带的右端。

当 $E=0$ 时，自由传播为 $\begin{pmatrix}1&a\\0&1\end{pmatrix}$，得到半迹 $1+\lambda a/2>1$。负能量 $E=-\kappa^2$、$\kappa>0$ 时，将自由解改为双曲函数，得到
$$
 \Delta=\cosh(\kappa a)+\frac{\lambda}{2\kappa}\sinh(\kappa a)>1 .
$$
重复命题 17.1 的论证：从一个固定内点的函数值恢复导数时，系数换成 $s$ 或 $\sinh(\kappa s)/\kappa$，仍非零，故无有界非零解。最后，在半迹为 $\pm1$ 时，若 $P(k)=\pm I$，它的右上角 $\sin(ka)/k$ 必为零，于是自由传播已是 $\pm I$，但随后 $\lambda>0$ 的跳跃使 $P(k)$ 不可能仍是标量矩阵。故其实是该重特征值的非平凡 Jordan 情形；只有特征线上的解在向两侧延伸时有界，其余含随格数线性增长的项。

**推论 17.3（高能带隙的两种宽度）。** 固定 $a,\lambda$，当 $n\to\infty$，
$$
 d_n=\frac{2\eta}{n\pi}+O(n^{-3}),\qquad
 \frac{(n\pi+d_n)^2-(n\pi)^2}{a^2}\longrightarrow\frac{2\lambda}{a}.
 \tag{17.5}
$$

**证明。** 由 $\tan(d_n/2)\ge d_n/2$，得 $0<d_n\le 2\eta/(n\pi)$。因此可在 (17.3) 中写 $\tan(d_n/2)=d_n/2+O(d_n^3)$，得到 $\eta=(n\pi)d_n/2+O(n^{-2})$，再除以 $n\pi/2$。能量宽度的分子展开为 $2n\pi d_n+d_n^2$，趋于 $4\eta=2\lambda a$。所以在波数轴上的带隙逐渐窄下去，并不意味着同一带隙以能量计也趋于零。

## 17.4 切下有限段，又回到透射问题

若只在 $a,2a,\ldots,Na$ 保留接点，单胞仍从一个右侧边界走到下一边界右侧。自由传播在行波坐标中对角，两元模均为 $1$；而
$$
 W_k^{-1}J_\lambda W_k
 =\begin{pmatrix}
 1+\lambda/(2ik)&\lambda/(2ik)\\
 -\lambda/(2ik)&1-\lambda/(2ik)
 \end{pmatrix}.
$$
因此有限段的单胞 $|\beta|=\lambda/(2k)$。定理 16.1 给出
$$
 T_N(k)=\left[1+\frac{\lambda^2}{4k^2}\,U_{N-1}(\Delta(k))^2\right]^{-1}.
 \tag{17.6}
$$
这就把两种读数连起来：无限模型的禁带在有限模型中对应透射衰减，允许带内部则能出现完全透射的共振。有限段与无限段仍是不同问题；例如在 $\Delta(k)=1$ 的点上，无限点阵有一条有界 Bloch 解，但有限段的透射率随长度按二次方衰减。

## 17.5 习题

<div data-mb-exercise="ch17-ex01">

**17.1** 选 $ka=3\pi/4$、$\eta=3\pi/4$。求 $\Delta(k)$ 与两个 Bloch 乘子，并求保留有限 $N$ 个接点时，偶数 $N$ 和奇数 $N$ 的透射率。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 若 $\lambda a=\pi$，用 (17.3) 精确求最低允许带的两端波数及两端能量。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 在 $ka=n\pi$、$n\ge1$ 时，直接算有限段的端点矩阵 $P(k)^N$，说明其透射率为何与在同一波数下一个强度为 $N\lambda$ 的接点相同。再用 (17.6) 核对。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 固定 $n$ 与 $a$，令 $\eta\to\infty$。证明 $d_n\to\pi$，且 $\eta(\pi-d_n)\to 2(n+1)\pi$，并据此算第 $n$ 条允许带的能量宽度乘以 $\eta$ 的极限。

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 固定 $n$ 与 $a$，改令 $\eta\downarrow0$。证明 $d_0\sim\sqrt{2\eta}$，而 $n\ge1$ 时 $d_n\sim2\eta/(n\pi)$。由此比较最低能量阈值与固定正编号带隙的能量宽度各自的一阶大小。

</div>

[查看习题解答](SOLUTIONS.md#第十七章)
