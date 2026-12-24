# 第五十七章　几乎解析延拓：让 Cauchy 核能够处理光滑实函数

实轴上的光滑函数未必能延成全纯函数，但可以延成一个在靠近实轴时非常接近满足 Cauchy–Riemann 方程的函数。做法并不神秘：在虚方向写一份有限的 Taylor 多项式，最高项以外的导数就会逐级抵消。这个抵消是有用途的。实谱附近的预解式会带来 $1/|\operatorname{Im}z|$ 型分母；若 $\bar\partial$ 的误差在实轴消失得足够快，仍能用 Cauchy–Green 积分重建光滑函数，并在一个具体例子中控制函数对矩阵的扰动。

## 57.1 有限阶：相邻项刚好抵消

令 $z=x+iy$，$\bar\partial=\tfrac12(\partial_x+i\partial_y)$。若 $f\in C_c^{m+1}(\mathbb R)$，选 $\chi\in C_c^\infty(\mathbb R)$，在 $|y|\le1$ 内为一。令

$$
F_m(x+iy)=\chi(y)\sum_{k=0}^m f^{(k)}(x)\frac{(iy)^k}{k!}.
$$

它在实轴上就是 $f$。每个 $k\ge1$ 项对 $i\partial_y$ 求导，给 $-f^{(k)}(x)(iy)^{k-1}/(k-1)!$，与前一项对 $\partial_x$ 的导数反号。因此在 $|y|\le1$ 只有最高项留下：

$$
\bar\partial F_m(x+iy)=\frac12 f^{(m+1)}(x)\frac{(iy)^m}{m!}.
$$

远离实轴，另有一项来自 $\chi'$，但它不影响在 $y=0$ 处的消失阶。因此这不是把 $f$ 真正作解析延拓；它只把违背全纯性的误差压到了要求的阶数。

## 57.2 光滑情形可以匹配所有阶

若 $f\in C_c^\infty(\mathbb R)$，可像 [Borel 引理](56_borel_lemma_and_smooth_taylor_jets.md) 一样，对第 $k$ 项使用独立的 $\chi(\lambda_k y)$。对混合导数 $\partial_x^a\partial_y^b$，其范数由一个依赖 $k,a,b,f,\chi$ 的常数乘 $\lambda_k^{b-k}$ 控制。取 $\lambda_k\ge2^k$ 足够大，使对每个 $a+b<k$，对应范数都不超过 $2^{-k}$。这只有有限个条件；然后每个固定阶数的导数级数一致收敛，得到紧支撑的 $C^\infty$ 函数 $F$，且

$$
\partial_y^k F(x,0)=i^k f^{(k)}(x).
$$

进而 $\partial_y^k\bar\partial F(x,0)=0$ 对所有 $k$ 成立：$\partial_x\partial_y^k$ 给 $i^kf^{(k+1)}$，$i\partial_y^{k+1}$ 给它的负值。由 Taylor 余项和紧支撑，在每个指定的 $N$ 下都有 $\bar\partial F(x+iy)=O_N(|y|^N)$（一致于 $x$）。这样的延拓称为几乎解析延拓，不要求它离开实轴后真的全纯。

## 57.3 Cauchy–Green 积分与实谱的分母

若 $F$ 是紧支撑的 $C^1$ 平面函数，在大圆内删去以 $w$ 为中心的小圆，对 $F(z)/(z-w)$ 使用 Green 公式。外边界积分为零，内边界方向为负，令小圆半径趋零时贡献 $-2\pi i F(w)$。于是

$$
F(w)=-\frac1\pi\int_{\mathbb C}
              \frac{\bar\partial F(z)}{z-w}\,dA(z).
$$

平面上 $|z-w|^{-1}$ 在奇点处局部可积，故单个 $w$ 无需另作主值。现在取有限维自伴矩阵 $A$，对各实本征值 $w$ 应用此式并按谱分解组合。选 $F_m$ 为实函数 $f$ 的延拓，则

$$
f(A)=-\frac1\pi\int_{\mathbb C}\bar\partial F_m(z)
                           (zI-A)^{-1}\,dA(z).
$$

在 $m\ge1$ 时，可用 $\|(zI-A)^{-1}\|\le1/|\operatorname{Im}z|$ 与消失阶保证这个矩阵值积分绝对收敛。对另一同维数的自伴矩阵 $B$，预解式差等于 $(zI-A)^{-1}(A-B)(zI-B)^{-1}$，因而当 $m\ge2$，

$$
\|f(A)-f(B)\|\le \frac{\|A-B\|}{\pi}
       \int_{\mathbb C}\frac{|\bar\partial F_m(z)|}
                              {|\operatorname{Im}z|^2}\,dA(z).
$$

这个证书说明 $C_c^3$ 函数可用二阶延拓得到与矩阵维数无关的扰动常数。它没有说任意标量 Lipschitz 函数都能用同一证明做到这一点；这里的可积性确实用了额外的光滑度。

## 57.4 习题

<div data-mb-exercise="ch57-ex01">

**1. 保留一次项改变了什么？** 让 $\chi=1$ 的区域内先取 $F_0(x+iy)=f(x)$，再取 $F_1=f(x)+iy f'(x)$。分别计算 $\bar\partial$，说明为什么加上看似很小的一次项会改变误差阶。

</div>

<div data-mb-exercise="ch57-ex02">

**2. 哪个指数决定能否压下混合导数？** 对第 $k$ 项 $f^{(k)}(x)(iy)^k\chi(\lambda_k y)/k!$，写出 $\partial_x^a\partial_y^b$ 的缩放估计。解释要求所有 $a+b<k$ 的范数同时小是可行的，而不能期待同样的方法压小 $b=k$ 的范数。

</div>

<div data-mb-exercise="ch57-ex03">

**3. 检查 Cauchy–Green 的符号。** 令 $F(z)=\eta(|z|^2)$，其中 $\eta$ 光滑紧支撑且 $\eta(0)=1$。在 $w=0$ 代入 Cauchy–Green 公式，用极坐标把右侧直接算成一。

</div>

<div data-mb-exercise="ch57-ex04">

**4. 预解式差为什么需要两次消失？** 对自伴矩阵 $A,B$ 推导预解式差恒等式。在用 $|y|^{-1}$ 逐因子控制的证明中，判定 $F_1$ 和 $F_2$ 哪一个能保证差积分的绝对收敛。

</div>

<div data-mb-exercise="ch57-ex05">

**5. 换一个延拓，答案会不会变？** 若两个紧支撑的 $C^1$ 函数 $F,G$ 在实轴都等于 $f$，说明对固定实数 $w$，两个 Cauchy–Green 积分相同。若二者另具有至少一阶的 $\bar\partial$ 消失，证明相应的矩阵值积分也相同。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
