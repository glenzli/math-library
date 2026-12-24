# 第三十六章　变形的 Cauchy 核与 Hall–Littlewood 单行函数

普通 Cauchy 核中的一个因子 $(1-x_iy_j)^{-1}$ 给每种重数同样的系数。若把它改成 $(1-tx_iy_j)/(1-x_iy_j)$，一次或多次使用这个位置都得到因子 $1-t$，零次则仍是系数一。这个小改动可沿两条路径读取：按变量的使用情况展开，得到变形的完全对称函数；按幂和展开，得到新的内积。两条路径在同一个核里相遇。

## 36.1 改变对角权重，而不是改变幂和基

令 $t$ 是不定元，系数域取 $K=\mathbb Q(t)$。记 $\Lambda_K$ 为对称函数环，在正整数 $r$ 上以幂和 $p_r$ 作为代数生成元，定 $\deg p_r=r$。对分拆 $\lambda$，写 $p_\lambda=\prod_j p_{\lambda_j}$。沿用[第六章](06_cauchy_identity_and_hall_pairing.md)的 $z_\lambda=\prod_{r\ge1}r^{c_r}c_r!$，其中 $c_r$ 是部件 $r$ 的重数。固定次数的幂和基在该章已由 Cauchy 核得到。空分拆给 $p_\varnothing=z_\varnothing=1$。

记 $b_\lambda(t)=\prod_j(1-t^{\lambda_j})$，空积是一。定义 $K$ 上的对称双线性型

$$
\langle p_\lambda,p_\mu\rangle_t
=\delta_{\lambda,\mu}\frac{z_\lambda}{b_\lambda(t)}.
$$

由于每一对角元都非零，它在每个齐次分量上非退化。这个配对在 $t=0$ 时与第六章的 Hall 内积一致；$t=1$ 时一般不能直接代入分母，故此处只在有理函数域上定义它。

在两组对称函数变量 $X,Y$ 里，按双次数 $(d,d)$ 逐级读下列级数：

$$
\mathcal K_t(X,Y)=
\exp\!\left(\sum_{r\ge1}\frac{1-t^r}{r}p_r(X)p_r(Y)\right)
=\sum_\lambda\frac{b_\lambda(t)}{z_\lambda}p_\lambda(X)p_\lambda(Y).
$$

固定双次数只需有限项。最后的系数来自第 $r$ 类指数项取 $c_r$ 次时的除数 $r^{c_r}c_r!$。因此，对每个 $f\in\Lambda_K$，

$$
\langle f(X),\mathcal K_t(X,Y)\rangle_{t,X}=f(Y).
$$

先对一个幂和基元求值，唯有同一分拆的项保留，两个对角系数相消；再线性延拓即可。若把两组变量都取为有限变量列，$\log(1-u)=-\sum_{r\ge1}u^r/r$ 给出

$$
\mathcal K_t(X,Y)=\prod_{i,j}\frac{1-tx_i y_j}{1-x_i y_j}.
$$

允许多加取值为零的变量不会改变该式。固定次数时取足够多的变量，即还原稳定系数。

## 36.2 一个变量的分组产生一对对偶基

定义单行生成函数

$$
Q(u)=\sum_{r\ge0}q_r u^r
=\exp\!\left(\sum_{j\ge1}\frac{1-t^j}{j}p_j u^j\right)
=\prod_i \frac{1-tx_i u}{1-x_i u}.
$$

其中 $q_0=1$，系数 $q_r$ 齐次次数为 $r$。令 $q_\lambda=\prod_j q_{\lambda_j}$，并用 $m_\lambda$ 记单项对称函数。对 $r\ge1$，$q_r$ 也是 Hall–Littlewood 单行记号中的 $Q_{(r)}$；在本章，它由上述生成函数确定。

**定理 36.1（变形完全对称函数与单项基对偶）。** 对任意分拆 $\lambda,\mu$，

$$
\langle q_\lambda,m_\mu\rangle_t=\delta_{\lambda,\mu}.
$$

**证明。** 将 $\mathcal K_t(X,Y)$ 先按每个 $y_j$ 分组，得 $\prod_j Q_X(y_j)$。选出指定的 $y$ 单项式后，系数是各个 $q$ 的乘积；当指数重排成同一分拆 $\lambda$ 时，此乘积一律是 $q_\lambda(X)$。按所有不同的 $y$ 单项式归组，得到

$$
\mathcal K_t(X,Y)=\sum_\lambda q_\lambda(X)m_\lambda(Y).
$$

将 $m_\mu(X)$ 与此核的 $X$ 端配对，用再生恒等式得到 $m_\mu(Y)$。比较 $Y$ 的单项对称函数系数，并用双线性型的对称性，即得公式。同一次数的 $q_\lambda$ 数量与单项基相同，而对偶等式保证线性无关，所以它们也是一组基。

可直接计算每个单行函数的权。由于每个变量因子为 $1+(1-t)\sum_{a\ge1}(x_i u)^a$，某个单项式每有一个正指数，就贡献一个 $1-t$；因此

$$
q_r=\sum_{\lambda\vdash r}(1-t)^{\ell(\lambda)}m_\lambda\qquad(r\ge1).
$$

例如 $q_2=(1-t)m_{(2)}+(1-t)^2m_{(1,1)}$。$t=0$ 时，所有单项指数形状的权都是一，回到 $h_r$；$t=1$ 时 $q_r$ 对 $r\ge1$ 为零，但先除以 $1-t$ 后取 $t=1$，只保留长度为一的 $m_{(r)}$。这里特殊值来自多项式系数，不来自对有理内积的非法特化。

## 36.3 乘幂和的伴随是微分

把 $p_r^\perp$ 定义为乘法 $f\mapsto p_rf$ 相对于 $\langle\, ,\,\rangle_t$ 的伴随，即 $\langle p_rf,g\rangle_t=\langle f,p_r^\perp g\rangle_t$。幂和基的对角权重给出它的显式作用。

**命题 36.2。** 对 $r\ge1$，

$$
p_r^\perp=\frac{r}{1-t^r}\,\frac{\partial}{\partial p_r}.
$$

因此将 $Q(u)$ 的各系数视为乘法算子，再逐项取伴随，有

$$
Q^\perp(u)g
=\exp\!\left(\sum_{r\ge1}u^r\frac{\partial}{\partial p_r}\right)g
=g(p_1+u,p_2+u^2,\dots).
$$

**证明。** 在 $f=p_\lambda,g=p_\mu$ 时，若 $\mu$ 不由 $\lambda$ 加上一个部件 $r$ 得到，则两边均为零。否则 $\mu$ 中 $r$ 的重数比 $\lambda$ 多一，令该重数为 $c$，则
$z_\mu/b_\mu(t)$ 与 $z_\lambda/b_\lambda(t)$ 的比恰是 $rc/(1-t^r)$，这也是所给导数作用在 $p_\mu$ 上的系数。故公式给出了伴随。$Q$ 生成式的乘法算子互相交换，对应偏导也互相交换，逐项取伴随后得到指数中的导数；对任意多项式 $g$，泰勒公式把各因子的平移合并成最后一式。$g$ 只含有限个幂和且各次数有限，故实际只涉及有限多非零导数。

乘法里的 $1-t^r$ 与伴随公式里的分母恰好约去，留下一个不带参数的平移。[下一章](37_vertex_operators_and_two_row_raising.md)将把生成函数乘法和平移交错使用，让两行之间的次数转移从同一个因子中读出来。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1** 从指数生成式求 $q_1,q_2$ 的幂和坐标，再将 $q_2$ 写成单项对称函数。核对两种写法中的 $m_{(2)}$ 和 $m_{(1,1)}$ 系数。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2** 在次数二，直接用对角的幂和内积求 $q_{(2)},q_{(1,1)}$ 与 $m_{(2)},m_{(1,1)}$ 之间的四个配对值。不要只引用定理 36.1。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3** 对 $r\ge1$，计算多项式 $\left.\frac{\partial q_r}{\partial t}\right|_{t=1}$。解释它与先除 $1-t$ 再令 $t=1$ 的结果之间的符号差。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4** 令 $X=(x)$、$Y=(y_1,y_2)$，从乘积核直接求 $x^2$ 的系数。再用第 36.2 节的单项对偶展开核对这一系数。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5** 多项式 $g=p_1p_2$。计算各 $q_r^\perp g$，并说明为什么当 $r>3$ 时它们全为零。这里 $q_r^\perp$ 指乘以 $q_r$ 的伴随算子。

</div>
