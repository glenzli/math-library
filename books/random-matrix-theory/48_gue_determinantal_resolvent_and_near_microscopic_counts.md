# 第四十八章　行列式核再压一次方差：能数到多短的区间

上章得到的 $n^{-2/3}$ 是使用矩阵坐标的高斯方差界所能保证的宽度，并不是 GUE 体内平均间距的尺度。第十一章的行列式核提供另一种估计：求和统计量的方差至多是单点平方的积分，而且被减掉的项恰好非负。将这项有限维性质代入同一个回路方程，就能证明只要区间含有趋于无穷多个平均间距，按照半圆密度来数仍然成立。

## 48.1　核方差可以控制复值预解式

沿用第十一章的 Hermite 投影核 $K_n(x,y)=\sum_{a=0}^{n-1}\phi_a(x)\phi_a(y)$，其中 $\phi_a$ 实值且正交归一。对有界可测的复函数 $f$，定义 $X_f=\sum_{i=1}^n f(\lambda_i)$，并记 $\operatorname{Var}_{\mathbb C}(X_f)=\mathbb E|X_f-\mathbb E X_f|^2$。

**引理 48.1（投影核的复方差上界）。** 有
$$
\operatorname{Var}_{\mathbb C}(X_f)
=\int |f(x)|^2 K_n(x,x)\,dx
 -\sum_{a,b=0}^{n-1}\left|\int f(x)\phi_a(x)\phi_b(x)\,dx\right|^2
\le\int |f(x)|^2 K_n(x,x)\,dx.
\tag{48.1}
$$

**证明。** 将 $\mathbb E[X_f\overline{X_f}]$ 分成同标号与异标号两部分，再用定理 11.1 的一、二点相关函数。与命题 11.2 同样，减去 $|\mathbb E X_f|^2$ 会抵消对角密度的乘积项，剩下
$$
\int |f(x)|^2K_n(x,x)\,dx
-\iint f(x)\overline{f(y)}|K_n(x,y)|^2\,dx\,dy .
$$
后一积分展开投影核平方，按有限的 $a,b$ 求和，等于 (48.1) 中所写的模平方之和。积分绝对收敛，因为 $f$ 有界、投影基正交归一且和式有限。当 $n=1$ 时二阶相关行列式恒为零，也保留同一展开。证毕。

**定理 48.2（接近微观宽度的预解式界）。** 对 $z=E+i\eta$、$E\in\mathbb R$、$\eta>0$，令 $B=(n\eta)^{-1}$。在第四十六章的 GUE 归一化下，
$$
\operatorname{Var}_{\mathbb C}(G_n(z))\le -B\operatorname{Im}M_n(z),
\qquad
|M_n(z)-G_{\mathrm{sc}}(z)|\le B,
\qquad
\mathbb E|G_n(z)-G_{\mathrm{sc}}(z)|^2\le B+2B^2.
\tag{48.2}
$$

**证明。** 在 (48.1) 取 $f(x)=(z-x)^{-1}$，它有界且 $X_f=nG_n$。一维恒等式 $|z-x|^{-2}=-\eta^{-1}\operatorname{Im}(z-x)^{-1}$，以及 $\mathbb E X_f=\int f(x)K_n(x,x)\,dx$，将第一项除以 $n^2$ 改写为 $-B\operatorname{Im}M_n$。再用精确回路方程 (46.4)：它的误差绝对值至多等于这个方差上界，而左边有两个因子 $M_n-G_{\mathrm{sc}}$ 和 $M_n-(z-G_{\mathrm{sc}})$。第二个因子的模至少是 $-\operatorname{Im}M_n>0$，由两根的半平面位置得出，因此消去它就给中间式。最后由 $-\operatorname{Im}G_{\mathrm{sc}}\le1$，有 $-\operatorname{Im}M_n\le1+B$；将方差和偏差平方相加即得最后一式。证毕。

这条方差界与 (46.6) 的带虚部界相比，所乘因子从 $(n^2\eta^3)^{-1}$ 变成 $(n\eta)^{-1}$。当 $\eta<n^{-1/2}$ 时，新的界更小；用较粗的非负减项估计反而足以跨过上章的宽度限制。这一步使用的是 GUE 的投影核，不是任意协方差匹配的 Hermitian 随机阵都能照用。

## 48.2　脱离平滑：几乎到达平均间距

**定理 48.3（任意发散个平均间距上的缩窗计数）。** 对确定的闭区间 $I_n$，设长度 $\ell_n\to0$ 且 $n\ell_n\to\infty$，中点 $E_n\to E_0\in\mathbb R$。则在本章的 GUE 模型中，
$$
\frac{N_{I_n}}{n\ell_n}\longrightarrow \rho_{\mathrm{sc}}(E_0)
\quad\text{在 }L^2\text{ 中}.
\tag{48.3}
$$

**证明。** 令 $\eta_n=\sqrt{\ell_n/n}$，则 $\eta_n/\ell_n=(n\ell_n)^{-1/2}\to0$，而 $n\eta_n=\sqrt{n\ell_n}\to\infty$。记 $B_n=(n\eta_n)^{-1}$，定理 48.2 给 $-\operatorname{Im}M_n(E+i\eta_n)\le1+B_n\le2$ 对所有实 $E$ 最终成立。第四十六章练习 46.3 于是给期望谱质量 $\mathbb E\mu_n(J)\le C(|J|+\eta_n)$（用半径为 $\eta_n$ 的区间覆盖 $J$）。这正是引理 47.2 的证明需要的唯一关于随机谱的输入。用该引理中的同一层分解，得到
$$
\mathbb E\big|\mu_n(I_n)-(P_{\eta_n}*\mu_n)(I_n)\big|
\le C\eta_n(1+\log(\ell_n/\eta_n)).
$$
归一化除以 $\ell_n$ 后趋零。再把定理 48.2 的均方界沿 $I_n$ 积分；与定理 47.3 的计算相同，平滑质量除以 $\ell_n$ 后与半圆同样处理的期望绝对差至多 $\pi^{-1}\sqrt{B_n+2B_n^2}$，趋零。半圆 Poisson 平滑密度一致趋向其连续密度，故最终 $N_{I_n}/(n\ell_n)\to\rho_{\mathrm{sc}}(E_0)$ 在 $L^1$ 中成立。

现在对 (48.1) 取 $f=\mathbf1_{I_n}$，得到 $\operatorname{Var}N_{I_n}\le\mathbb E N_{I_n}$。刚得出的 $L^1$ 收敛蕴含 $\mathbb E N_{I_n}/(n\ell_n)\to\rho_{\mathrm{sc}}(E_0)$，故
$$
\operatorname{Var}\left(\frac{N_{I_n}}{n\ell_n}\right)
\le\frac{1}{n\ell_n}\,\frac{\mathbb E N_{I_n}}{n\ell_n}\longrightarrow0.
$$
加上期望收敛便得 $L^2$ 结论。证毕。

如果 $E_0\in(-2,2)$，$\rho_{\mathrm{sc}}(E_0)>0$，上式确定了实际的局部计数主项；若 $E_0$ 位于边缘，该归一化只给零。要在谱边测到非零的主项，须把尺度改为该处的半圆质量：密度以平方根消失，长度为 $\ell$ 的窗口内预期特征值数量级改成 $n\ell^{3/2}$。

## 习题

[查看本章题解](SOLUTIONS.md#第四十八章)

<div data-mb-exercise="ch48-ex01">

**练习 48.1（乘虚数单位不能使方差变负）。** 设 $f=i\mathbf1_A$。用 (48.1) 写出 $X_f$ 的复方差，并与命题 11.2 的计数方差比较。对普通中心化平方 $\mathbb E[(X_f-\mathbb EX_f)^2]$，结果又是什么？

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2（只有一个粒子时）。** 取 $n=1$，用 (48.1) 化出 $X_f$ 的方差，说明所减项为何就是 $|\mathbb E X_f|^2$。若 $f$ 是常数，哪里发生完全抵消？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3（何时两条界交叉）。** 对 $\eta=n^{-s}$，$s>0$，比较 (46.6) 和 (48.2) 中乘在 $-\operatorname{Im}M_n$ 前的因子。分别讨论 $s<1/2$、$s=1/2$、$s>1/2$；在 $s=1$ 时，新界是否保证均方误差趋零？

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4（体内的对数宽度）。** 固定 $E_0\in(-2,2)$ 与 $c>0$，取以 $E_0$ 为中心、长度 $(\log n)^c/n$ 的区间（$n\ge2$）。算出定理 48.3 选用的平滑宽度，给出计数除以 $(\log n)^c$ 的极限。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5（不用独立性也可给相对波动上界）。** 假定 $I_n$ 满足定理 48.3 的条件且 $E_0\in(-2,2)$。利用 (48.1)，证明 $\operatorname{Var}(N_{I_n})/(\mathbb E N_{I_n})^2=O((n\ell_n)^{-1})$，并写出相对于精确期望的 Chebyshev 界。

</div>
