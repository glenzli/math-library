# 第五十七章　几乎解析延拓与 Cauchy–Green 公式

实轴上的光滑函数一般不能延拓为全纯函数，但可以构造其几乎解析延拓，使 $\bar\partial$ 在实轴附近具有指定的消失阶。本章首先利用虚方向的 Taylor 多项式与逐项抵消构造有限阶延拓，再借助 Borel 型构造得到无限阶延拓，最后通过 Cauchy–Green 公式推导有限维自伴矩阵函数的扰动估计。

## 57.1　有限阶几乎解析延拓

令 $z=x+iy$，$\bar\partial=\tfrac12(\partial_x+i\partial_y)$。对非负整数 $m$，若 $f\in C_c^{m+1}(\mathbb R)$，选 $\chi\in C_c^\infty(\mathbb R)$，在 $|y|\le1$ 内为一。令

$$
F_m(x+iy)=\chi(y)\sum_{k=0}^m f^{(k)}(x)\frac{(iy)^k}{k!}.
$$

该函数在实轴上的限制为 $f$。对每个 $k\ge1$ 的项应用 $i\partial_y$ 得 $-f^{(k)}(x)(iy)^{k-1}/(k-1)!$，与前一项对 $\partial_x$ 的导数反号。因此在 $|y|\le1$ 区域内仅剩最高阶项：

$$
\bar\partial F_m(x+iy)=\frac12 f^{(m+1)}(x)\frac{(iy)^m}{m!}.
$$

远离实轴，还需计入截断函数的导数 $\chi'$ 所产生的项，但它不影响在 $y=0$ 处的消失阶。因此延拓不必全纯，但其非全纯部分满足所需的消失阶估计。

## 57.2　无限阶几乎解析延拓

若 $f\in C_c^\infty(\mathbb R)$，可像 [Borel 引理](56_borel_lemma_and_smooth_taylor_jets.md) 一样，对第 $k$ 项使用独立的 $\chi(\lambda_k y)$。对混合导数 $\partial_x^a\partial_y^b$，其范数由一个依赖 $k,a,b,f,\chi$ 的常数乘 $\lambda_k^{b-k}$ 控制。取 $\lambda_k\ge2^k$ 充分大，使所有 $a+b<k$ 对应的范数均不超过 $2^{-k}$。每个固定 $k$ 只需满足有限个条件。故对每个固定导数阶数，相应级数一致收敛，得到紧支撑的 $C^\infty$ 函数 $F$，且

$$
\partial_y^k F(x,0)=i^k f^{(k)}(x).
$$

进而 $\partial_y^k\bar\partial F(x,0)=0$ 对所有 $k$ 成立：$\partial_x\partial_y^k F(x,0)=i^kf^{(k+1)}(x)$，而 $i\partial_y^{k+1}F(x,0)$ 是其相反数。由 Taylor 余项和紧支撑，对于每个非负整数 $N$ 都有 $\bar\partial F(x+iy)=O_N(|y|^N)$（一致于 $x$）。这样的延拓称为几乎解析延拓，不要求它在实轴之外全纯。

## 57.3　Cauchy–Green 公式与自伴矩阵函数

若 $F$ 是紧支撑的 $C^1$ 平面函数，在大圆内删去以 $w$ 为中心的小圆，对 $F(z)/(z-w)$ 使用 Green 公式。外边界积分为零，内边界方向为负，令小圆半径趋零时贡献 $-2\pi i F(w)$。所用 Green 公式为 $\int_{\partial\Omega}H\,dz=2i\int_\Omega\bar\partial H\,dA$，其中边界取正向、$dA=dx\,dy$。在删去小圆的区域上，$\bar\partial(F(z)/(z-w))=\bar\partial F(z)/(z-w)$。由局部可积性取极限，得到

$$
F(w)=-\frac1\pi\int_{\mathbb C}
              \frac{\bar\partial F(z)}{z-w}\,dA(z).
$$

平面上 $|z-w|^{-1}$ 在奇点处局部可积，故单个 $w$ 无需按主值意义解释。现在取有限维自伴矩阵 $A$，对各实本征值 $w$ 应用此式并利用谱分解求和。若 $f\in C_c^{m+1}(\mathbb R)$ 且 $m\ge1$，选取 57.1 构造的有限阶延拓 $F_m$，得到

$$
f(A)=-\frac1\pi\int_{\mathbb C}\bar\partial F_m(z)
                           (zI-A)^{-1}\,dA(z).
$$

在 $m\ge1$ 时，可用 $\|(zI-A)^{-1}\|\le1/|\operatorname{Im}z|$ 与消失阶保证这个矩阵值积分绝对收敛。对另一同维数的自伴矩阵 $B$，在 $z\notin\mathbb R$ 时预解式差等于 $(zI-A)^{-1}(A-B)(zI-B)^{-1}$，因而当 $m\ge2$，

$$
\|f(A)-f(B)\|\le \frac{\|A-B\|}{\pi}
       \int_{\mathbb C}\frac{|\bar\partial F_m(z)|}
                              {|\operatorname{Im}z|^2}\,dA(z).
$$

上述估计表明 $C_c^3$ 函数可用二阶延拓得到与矩阵维数无关的扰动常数。这里的可积性依赖于附加光滑度，不能据此断言任意标量 Lipschitz 函数均满足同一扰动估计。

## 57.4 习题

<div data-mb-exercise="ch57-ex01">

**习题 57.1（一次延拓的消失阶）。** 设 $f\in C_c^2(\mathbb R)$。在 $\chi=1$ 的区域内先取 $F_0(x+iy)=f(x)$，再取 $F_1=f(x)+iy f'(x)$。分别计算 $\bar\partial$，说明加入一次项对消失阶的影响。

</div>

<div data-mb-exercise="ch57-ex02">

**习题 57.2（混合导数的伸缩估计）。** 设 $f\in C_c^\infty(\mathbb R)$。对第 $k$ 项 $f^{(k)}(x)(iy)^k\chi(\lambda_k y)/k!$，写出 $\partial_x^a\partial_y^b$ 的缩放估计。解释要求所有 $a+b<k$ 的范数同时小是可行的，而同一方法一般不能任意减小 $b=k$ 的范数。

</div>

<div data-mb-exercise="ch57-ex03">

**习题 57.3（Cauchy–Green 公式的符号）。** 令 $F(z)=\eta(|z|^2)$，其中 $\eta$ 光滑紧支撑且 $\eta(0)=1$。在 $w=0$ 代入 Cauchy–Green 公式，用极坐标把右侧直接算成一。

</div>

<div data-mb-exercise="ch57-ex04">

**习题 57.4（预解式差的可积性估计）。** 设 $f\in C_c^3(\mathbb R)$，对同维自伴矩阵 $A,B$ 推导预解式差恒等式。在用 $|y|^{-1}$ 逐因子控制的证明中，判定 $F_1$ 和 $F_2$ 哪一个能保证差积分的绝对收敛。

</div>

<div data-mb-exercise="ch57-ex05">

**习题 57.5（延拓选择的无关性）。** 若两个紧支撑的 $C^1$ 函数 $F,G$ 在实轴都等于 $f$，说明对固定实数 $w$，两个 Cauchy–Green 积分相同。若二者另具有至少一阶的 $\bar\partial$ 消失，证明相应的矩阵值积分也相同。

</div>

[本章习题解答](SOLUTIONS.md#第五十七章)
