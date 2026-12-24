# 第四十六章　到了临界维数，梯度还需要怎样的可积性才能保证连续

在维数为 $n$ 的空间里，普通 Sobolev 估计把高于 $n$ 次的梯度可积性变成连续性。但恰好走到 $n$ 次时，最大的梯度可以依次集中到越来越小的区域，在总量不变的情况下让函数值继续长高。要辨清阻碍在哪里，可以不只是统计梯度的 $n$ 次平均，而是按从大到小的顺序分别看各个体积刻度。本章给出这种端点条件的精确常数，也说明单个函数为何连续，而同范数的一族函数仍可能没有共同的连续模。

## 46.1 把核的奇异性写成体积刻度

设 $n\ge2$，记 $\omega_n=|B_1(0)|$、$\sigma_{n-1}=n\omega_n$，后者为单位球面的面积。对函数 $f$，记 $f^*$ 为 $|f|$ 的递减重排，即由超水平集的体积来重新排列其取值。在本章的归一化下，
$$
 \|f\|_{L^{p,q}}
 =\left(\int_0^\infty\bigl[s^{1/p}f^*(s)\bigr]^q\,\frac{ds}{s}\right)^{1/q}
         \quad(1\le q<\infty),
 \qquad
 \|f\|_{L^{p,\infty}}=\sup_{s>0}s^{1/p}f^*(s).
 \tag{46.1}
$$
特别地，$\|f\|_{L^{p,1}}=\int_0^\infty s^{1/p-1}f^*(s)\,ds$。令 $m_f(\lambda)=|\{|f|>\lambda\}|$，把 $f^*(s)$ 按水平层积分并交换顺序可得
$$
               \|f\|_{L^{p,1}}=p\int_0^\infty m_f(\lambda)^{1/p}\,d\lambda .
 \tag{46.2}
$$
由积分三角不等式，$\|f\|_{L^p}\le\int_0^\infty m_f(\lambda)^{1/p}\,d\lambda$，所以这里的 $L^{p,1}$ 要求至少和普通 $L^p$ 一样强。

**引理 46.1（一个近场重排估计）。** 对非负可测 $f$ 和任意 $x\in\mathbb R^n$、$r>0$，
$$
 \int_{|y-x|<r}\frac{f(y)}{|y-x|^{n-1}}\,dy
   \le \omega_n^{(n-1)/n}\int_0^{\omega_n r^n} f^*(s)s^{1/n-1}\,ds.
 \tag{46.3}
$$

**证明。** 对两个非负函数 $f,g$，用水平层表达 $\int fg$。每一对超水平集交集的测度不超过各自测度的较小值，重排成从零开始的两个区间时则取等；于是 $\int fg\le\int_0^\infty f^*(s)g^*(s)\,ds$。此处 $g(y)=|y-x|^{1-n}\mathbf1_{\{|y-x|<r\}}$，正的超水平集是同心球。半径为 $(s/\omega_n)^{1/n}$ 的球有体积 $s$，故在 $0<s<\omega_n r^n$ 时 $g^*(s)=\omega_n^{(n-1)/n}s^{1/n-1}$，更大 $s$ 时为零。代入即得。$\square$

## 46.2 沿射线回到无穷远，得到尖锐常数

**定理 46.2（Lorentz 端点 Sobolev 估计）。** 若 $u\in W^{1,1}(\mathbb R^n)$ 有紧支集，且 $|\nabla u|\in L^{n,1}$，则 $u$ 有唯一的连续代表，并且
$$
         \|u\|_\infty\le \frac{1}{n\omega_n^{1/n}}
                                \bigl\||\nabla u|\bigr\|_{L^{n,1}} .
 \tag{46.4}
$$
常数即使在紧支光滑函数中也不能缩小。

**证明。** 若 $u$ 光滑而紧支，从 $x$ 向单位方向 $\theta$ 走到函数已经为零的地方，便有 $u(x)=-\int_0^\infty \nabla u(x+s\theta)\cdot\theta\,ds$。作球面平均，再用极坐标：
$$
 u(x)=\frac{1}{\sigma_{n-1}}\int_{\mathbb R^n}
                \nabla u(y)\cdot K(x-y)\,dy,\qquad K(z)=\frac{z}{|z|^n}.
 \tag{46.5}
$$
点积由标量核 $|z|^{1-n}$ 控制，在 (46.3) 取 $r\to\infty$ 得 (46.4)。

对一般的紧支 $W^{1,1}$ 函数，直接用 (46.5) 右端定义 $U$，由 (46.3) 知道积分处处绝对收敛。设 $\chi$ 平滑，介于零与一，且在 $[0,1/2]$ 恒为零、在 $[1,\infty)$ 恒为一。令 $U_r$ 由把 $K$ 换成 $K_r(z)=\chi(|z|/r)K(z)$ 得到。$K_r$ 连续有界，且 $\|\nabla K_r\|_\infty\le C_n r^{-n}$，所以 $U_r$ 连续。被切掉部分一致满足
$$
       \|U-U_r\|_\infty
       \le \frac{1}{n\omega_n^{1/n}}\int_0^{\omega_n r^n}
                       (|\nabla u|)^*(s)s^{1/n-1}\,ds
       \longrightarrow0 .
$$
连续性于是传给 $U$。取紧支平滑的近似恒等核 $\rho_\varepsilon$，由核的局部可积性、$\nabla u\in L^1$ 与紧支集，允许把 $U*\rho_\varepsilon$ 的两次积分换序。这给出 $U*\rho_\varepsilon$ 正是 (46.5) 用于光滑函数 $u*\rho_\varepsilon$ 的右端，等于 $u*\rho_\varepsilon$。令 $\varepsilon\downarrow0$，两者在局部积分意义下回到 $U,u$，故 $U=u$ 几乎处处。两个连续代表若相异，差会在一片正测度的邻域非零，故代表唯一。

最后用 $u(x)=(1-|x|)_+$ 检查常数。它的梯度模等于 $\mathbf1_{B_1}$ 几乎处处，故 Lorentz 范数为 $n\omega_n^{1/n}$，而最大值为一，(46.4) 取等。用支在 $B_\varepsilon$ 的非负单位质量核平滑，平滑后的原点值仍至少 $1-\varepsilon$；梯度模不超过一，支在 $B_{1+\varepsilon}$，其 Lorentz 范数至多 $n\omega_n^{1/n}(1+\varepsilon)$。让 $\varepsilon$ 趋零，即证明光滑类中的最优性。$\square$

## 46.3 一族函数的连续模要看梯度在小体积里的尾部

从证明中可直接留下一个比较式。令 $C_*=(n\omega_n^{1/n})^{-1}$，对 $r>0$ 有
$$
 |U(x)-U(x')|
 \le 2C_*\int_0^{\omega_n r^n} (|\nabla u|)^*(s)s^{1/n-1}\,ds
        +C_n r^{-n}\|\nabla u\|_{L^1}|x-x'|.
 \tag{46.6}
$$
前一项来自两个端点各自的近场，后一项来自平滑截断核的 Lipschitz 估计。对于单个 $u$，先选小 $r$ 再选小距离即可；对整个函数族，若梯度的 $L^1$ 一致有界、且小体积尾积分一致趋零，这份估计就给出共同的连续模。总的 Lorentz 范数有界并不足以保证这个尾积分一致变小：把 $u(x)=(1-|x|)_+$ 缩到极小球内，范数不变，原点到边缘仍差一。

## 习题

<div data-mb-exercise="ch46-ex01">

**46.1** 令 $f=A\mathbf1_E$，其中 $A>0$、$0<|E|<\infty$。直接由 (46.1) 求它的 $L^{p,q}$ 范数或拟范数，包括 $q=\infty$；特别检查 $q=p$ 与普通 $L^p$ 的归一化。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2** 对 $u_\lambda(x)=u(x/\lambda)$ 求 $|\nabla u_\lambda|^*$ 和 $L^{n,1}$ 梯度范数，解释为什么它能保持端点估计不变。用缩小的帐篷函数给一个总范数有限却不等度连续的家族。

</div>

<div data-mb-exercise="ch46-ex03">

**46.3** 对 $u(x)=(R-|x|)_+$，计算 (46.5) 在 $x=0$ 的积分和 (46.4) 的两边，核对射线公式的符号与尺度。

</div>

<div data-mb-exercise="ch46-ex04">

**46.4** 设梯度模不超过 $M$，且梯度非零集测度不超过 $V$。从 (46.4) 推出 $\|u\|_\infty$ 的显式几何上界，并给出等号例子。只需要知道非零集体积，不需要它本身是球。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5** 设一族函数都有 $\|\nabla u\|_1\le B$，并且存在同一个函数 $\eta(r)\to0$，使 (46.6) 中的尾积分不超过 $\eta(r)$。对任意给定误差 $\varepsilon>0$，写出从选择 $r$ 到选择 $|x-x'|$ 的等度连续步骤。若尾界还满足 $\eta(r)\le C r^\beta$，给出从 (46.6) 直接读出的一个 Hölder 指数。

</div>

[本章习题解答](SOLUTIONS.md#第四十六章)
