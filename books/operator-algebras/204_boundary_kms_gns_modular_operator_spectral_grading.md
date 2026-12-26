# 第二百零四章　边界 KMS 态的 GNS 分次与离散模算子

自由群边界图代数的唯一 KMS 态已经由规范动力学和均匀柱测度精确确定。接下来要观察这一态的 GNS 表示中的无穷维弱闭代数，首先需要识别 Tomita 算子及其模算子。本章利用规范作用的整数度数分解 GNS Hilbert 空间，并由 KMS 恒等式得到取伴随对各度数空间范数的严格伸缩率。由此构造反酉共轭算子和对角正自伴算子，证明参考向量不仅循环而且对弱闭代数分离，再核对无界 Tomita 算子的图范数核心，确定模谱与模自同构群。

## 204.1　GNS 空间的规范整数度数

沿用边界交叉积 $B=C(\partial F_r)\rtimes_rF_r$（$r\ge2$）、$d=2r$、$q=d-1>1$。记 $\phi$ 为第 199 章的忠实唯一 $\beta_c=\log q$-KMS 态，$\alpha_t$ 为其规范动力学（$2\pi$ 周期）。取 GNS 表示 $(\pi,H,\Omega)$，内积对第二变量线性，
$$
\langle x\Omega,y\Omega\rangle=\phi(x^*y),
$$
以下省略 $\pi$ 写法，将 $x\Omega$ 理解为 $\pi(x)\Omega$。因 $\phi$ 忠实，$\pi$ 亦忠实。

$\phi$ 关于 $\alpha_t$ 不变，故在稠密子空间 $B\Omega$ 上的映射 $U_t(x\Omega)=\alpha_t(x)\Omega$ 保持内积、具有逆 $U_{-t}$，延拓为强连续酉群。定义整数谱子空间
$$
B_k=\{x\in B:\alpha_t(x)=e^{ikt}x\text{ 对所有 }t\in\mathbb R\},\quad
H_k=\overline{B_k\Omega}^{\,H}.
$$

**命题 204.1（规范度数的 Hilbert 直和）。** 各 $H_k$ 两两正交，且
$$
H=\bigoplus_{k\in\mathbb Z}H_k,\qquad
U_t|_{H_k}=e^{ikt}I.
\tag{204.1}
$$

**证明。** 若 $x\in B_k,y\in B_\ell$，则由态不变性，
$$
\phi(x^*y)=\phi(\alpha_t(x^*y))=e^{i(\ell-k)t}\phi(x^*y).
$$
若 $k\ne\ell$，可取 $t$ 使指数因子不是一，所以内积为零。由闭包，整个对应子空间正交。图路径多项式由有限个整数度数的路径项张成，且在 $B$ 中范数稠密，故其作用于 $\Omega$ 的向量张成在 $H$ 中稠密。这些向量属于 $H_k$ 的有限和，因此直和覆盖全部 $H$。$U_t$ 的特征值公式从稠密向量定义得到，再延拓至闭包。证毕。

对 $x\in B_k$ 有 $x^*\in B_{-k}$，且 $B_kB_\ell\subseteq B_{k+\ell}$，这是动力学的星同态和群特征乘法性质所给。

## 204.2　KMS 恒等式给出的伴随范数与反酉映射

**引理 204.2（每个度数的伴随伸缩率）。** 对 $x\in B_k$，
$$
\|x^*\Omega\|^2=q^{-k}\|x\Omega\|^2.
\tag{204.2}
$$

**证明。** 齐次元素 $x$ 整解析，$\alpha_{i\beta_c}(x)=e^{-k\beta_c}x=q^{-k}x$。KMS 恒等式作用于 $x,x^*$，得
$$
\|x^*\Omega\|^2=\phi(xx^*)
=\phi(x^*\alpha_{i\beta_c}(x))=q^{-k}\phi(x^*x),
$$
即结论。证毕。

**命题 204.3（规范分次的反酉共轭）。** 存在反酉对合 $J$，满足
$$
J(x\Omega)=q^{k/2}x^*\Omega\quad(x\in B_k).
\tag{204.3}
$$

**证明。** 对每个 $k$，定义 $J_k$ 在 $B_k\Omega$ 上由 (204.3) 给出。态忠实性保证 $x\Omega$ 唯一确定 $x$，而由 (204.2) 该反线性映射为等距。其像包含 $B_{-k}\Omega$（因伴随在 $B_k,B_{-k}$ 上双向对应、标量非零），故延拓为从 $H_k$ 到 $H_{-k}$ 的满反线性等距映射。两次应用的缩放因子为 $q^{k/2}$ 和 $q^{-k/2}$，伴随两次恢复原元素，所以 $J_{-k}J_k=I$。由 (204.1) 将这些反酉映射在正交分次上组合，得全空间反酉对合 $J$。证毕。

## 204.3　由右乘验证循环分离性

记 $M=\pi(B)''$ 为 GNS 表示生成的 von Neumann 代数。参考向量已对 $\pi(B)$ 循环，也对 $M$ 循环；为了使用 Tomita–Takesaki 理论还需要验证其分离性。

**定理 204.4（参考向量对弱闭代数分离）。** $\Omega$ 对 $M$ 循环并且分离，故向量态 $\widetilde\phi(x)=\langle\Omega,x\Omega\rangle$ 是 $M$ 上忠实正规状态。

**证明。** 对任意 $a\in B$ 定义有界算子 $R(a)=J\pi(a)^*J$，其范数等于 $\|\pi(a)\|$。先对 $a\in B_k$、$x\in B_\ell$，由 (204.3) 计算
$$
\begin{aligned}
R(a)(x\Omega)
&=J\pi(a^*)\big(q^{\ell/2}x^*\Omega\big)\\
&=q^{\ell/2}q^{(-k-\ell)/2}(a^*x^*)^*\Omega
=q^{-k/2}x a\Omega .
\end{aligned}
$$
因 $a^*x^*\in B_{-k-\ell}$，缩放指数正确。对任意齐次 $b\in B$，上式给 $\pi(b)R(a)(x\Omega)=R(a)\pi(b)(x\Omega)$，即左乘与这份缩放后的右乘相交换。各度数有限和在 $H$ 上给稠密向量，并且在 $B$ 中有限度数和范数稠密；由有界性，交换关系推广到任意 $a,b\in B$。所以 $R(B)\subseteq\pi(B)'=M'$。

取 $x=1$ 可知对每个齐次 $a$，$R(a)\Omega=q^{-k/2}a\Omega$；缩放非零，故 $R(B)\Omega$ 的线性张成稠密于 $H$。因此 $\Omega$ 对 $M'$ 循环。若 $x\in M$ 满足 $x\Omega=0$，则 $x$ 与 $M'$ 中每个算子交换，所以对任意 $y\in M'$，$x(y\Omega)=y(x\Omega)=0$。稠密性迫使 $x=0$，得 $\Omega$ 分离。

向量态在 $B(H)$ 及其 von Neumann 子代数上正规；若正元 $x\in M$ 的态值为零，则 $x^{1/2}\Omega=0$，由分离性得 $x=0$。这证得忠实正规状态。证毕。

这里不能仅从原 $C^*$ 代数的态忠实性直接断言 GNS 向量对其弱闭包分离；右乘构造是把这一零向量判据推广到弱闭代数的关键。

## 204.4　Tomita 算子核心及模谱

在直和 (204.1) 上定义正自伴算子 $D$：
$$
D|_{H_k}=q^{-k}I,\qquad
\operatorname{Dom}(D)=\left\{\xi=(\xi_k):
\sum_k q^{-2k}\|\xi_k\|^2<\infty\right\}.
$$
这是对角实正乘子给出的自伴算子；有限分次向量形成其平方根的图范数核心，平方根定义域由 $\sum_k q^{-k}\|\xi_k\|^2<\infty$ 给出。

**定理 204.5（模算子的离散分次计算）。** 对 $(M,H,\Omega)$ 的 Tomita 闭算子 $S$ 和模算子 $\Delta$，有
$$
S=JD^{1/2},\qquad \Delta=D .
\tag{204.4}
$$
所以对任意 $x\in B_k$，
$$
\Delta^{it}\pi(x)\Delta^{-it}=q^{-ikt}\pi(x)
=\pi(\alpha_{-t\log q}(x)).
\tag{204.5}
$$

**证明。** 因定理 204.4，原 Tomita 反线性算子 $S_0:x\Omega\mapsto x^*\Omega$（$x\in M$）有定义且可闭。由 (204.3)，对于任意 $x\in B_k$，
$$
JD^{1/2}x\Omega=J(q^{-k/2}x\Omega)=x^*\Omega.
$$
对有限齐次和亦相同。由于有限分次向量是 $D^{1/2}$ 的图范数核心，并且每个 $B_k\Omega$ 在 $H_k$ 中稠密（固定层的图范数只是常数倍原范数），所有有限齐次和的向量也是该核心。因此闭算子 $JD^{1/2}$ 的整个图由这类向量逼近，故 $JD^{1/2}\subseteq\overline{S_0}$。

反向，先对任意 $x\in B$，取规范圆周作用的 Fejér 有限 Fourier 和 $x_n$，其每项齐次且 $x_n\to x$ 于算子范数（连续周期函数的 Fejér 逼近，亦见第 24 章）。于是 $x_n\Omega\to x\Omega$、$x_n^*\Omega\to x^*\Omega$，由 $JD^{1/2}$ 闭性知其在 $x\Omega$ 上仍取 $x^*\Omega$。再给任意 $x\in M$，由 Kaplansky 密度定理取 $\pi(B)$ 中有界的网 $x_i$ 使其强星收敛到 $x$。特别 $x_i\Omega\to x\Omega$、$x_i^*\Omega\to x^*\Omega$。再次应用闭性知 $JD^{1/2}$ 在 $x\Omega$ 上与 $S_0$ 一致。故 $\overline{S_0}\subseteq JD^{1/2}$，得到等号。$J$ 反酉，$D^{1/2}$ 正自伴，因此该闭算子的模绝对值为 $D^{1/2}$，从 $\Delta=S^*S$ 得 $\Delta=D$。

给 $x\in B_k$、$y\in B_\ell$，$\pi(x)y\Omega$ 属于 $H_{k+\ell}$。左、右应用对角酉 $\Delta^{it}$ 的相应相位，得
$$
\Delta^{it}\pi(x)\Delta^{-it}y\Omega
=q^{i\ell t}q^{-i(k+\ell)t}\pi(x)y\Omega
=q^{-ikt}\pi(x)y\Omega.
$$
齐次向量的有限和稠密，故式 (204.5) 成立；右端按动力学的度数定义得到。证毕。

**推论 204.6（模谱和模周期）。** 每个 $H_k$ 非零，且
$$
\sigma(\Delta)=\{q^k:k\in\mathbb Z\}\cup\{0\}.
\tag{204.6}
$$
零不是特征值。模自同构群 $\sigma_t^{\widetilde\phi}$ 在 $\pi(B)$ 上为 $\pi\alpha_{-t\log q}$，其最小正周期为 $2\pi/\log q$。

**证明。** 对 $k\ge1$，取一条长 $k$ 的图路径 $\lambda$（例如连续走同一顶点自环），$S_\lambda\in B_k$，且 $\|S_\lambda\Omega\|^2=\phi(p_{r(\lambda)})=1/d>0$。负度数由 $S_\lambda^*$ 和 (204.2) 同样非零，零度数含 $\Omega$。由对角算子定义，各 $q^{-k}$ 均为特征值；其有限实数聚点只有零，而在其他有限数值之外，对角乘子的逆有统一界，故谱为上述闭集合。零不是特征值，因为每个对角乘子严格正。

模自同构群由 Tomita–Takesaki 理论定义为 $\Delta^{it}$ 实施的自同构，(204.5) 在齐次多项式上给与规范动力学的对应，由范数稠密性推广到 $\pi(B)$。因为整数度数，$2\pi/\log q$ 为周期；若 $t>0$ 是周期，则任意非零度数一元素要求 $q^{-it}=1$，故 $t$ 是 $2\pi/\log q$ 的正整数倍。由于 $\pi(B)$ 弱闭生成 $M$ 且模自同构正规，周期在 $M$ 上相同。证毕。

这里计算所得是这一特定忠实正规状态的模算子谱；不能仅凭单个态的模谱直接断言所有其他权的模谱或 Connes 类型子分类。下一章将至少证明此表示生成的代数为 III 型因子，并识别它的模固定代数。

## 习题

[查看本章题解](SOLUTIONS.md#第二百零四章)

<div data-mb-exercise="ch204-ex01">

**练习 204.1（路径向量的两种范数）。** 对 $F_2$，取长度二的图路径 $\lambda$，计算 $\|S_\lambda\Omega\|^2$、$\|S_\lambda^*\Omega\|^2$，核对 (204.2)。

</div>

<div data-mb-exercise="ch204-ex02">

**练习 204.2（反酉共轭的缩放）。** 对 $F_3$ 的 $x\in B_3$，写出 $J(x\Omega)$ 的表达式并说明它的范数；再验证对此向量施加一次 $J$ 得回 $x\Omega$。

</div>

<div data-mb-exercise="ch204-ex03">

**练习 204.3（右乘的规范度数）。** 设 $a\in B_{-2}$、$x\in B_1$。求 $R(a)(x\Omega)$，指明其所在 Hilbert 分次，并说明若再左乘 $b\in B_4$，最终所在分次为何。

</div>

<div data-mb-exercise="ch204-ex04">

**练习 204.4（对角定义域）。** 对 $F_2$，在每个 $H_{-n}$（$n\ge1$）取一个单位向量 $\eta_n$。令 $\xi=\sum_{n\ge1}3^{-n}\eta_n$，判断 $\xi$ 是否在 $\operatorname{Dom}(\Delta)$ 及 $\operatorname{Dom}(\Delta^{1/2})$ 中。

</div>

<div data-mb-exercise="ch204-ex05">

**练习 204.5（模周期与谱端点）。** 对 $F_4$ 写出模谱及最小正周期。证明 $\Delta$ 没有有界逆，尽管它没有零特征值。

</div>
