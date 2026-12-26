# 第一章　局部展开怎样换基点

在时空上观察 $f(t,x)=t+x^2$。若空间位移取 $\lambda$、时间位移取 $\lambda^2$，那么时间增量与空间增量的平方同时达到二阶。把 $t$ 只看成一个普通的一次坐标，就会把这两个贡献放在不同的层。再试一次换中心：空间的平方项会改变一次项和常数项，反过来一次项不会产生平方项。正则结构从这两点出发，用缩放给符号分层，用换中心的代数规则联系各层。

## 1.1　观察窗口决定次数

固定整数 $d\ge1$ 和尺度向量 $\mathfrak s=(s_1,\ldots,s_d)\in\{1,2,\ldots\}^d$。对 $h\in\mathbb R^d$ 和 $\lambda>0$ 记

$$
D_\lambda h=(\lambda^{s_1}h_1,\ldots,\lambda^{s_d}h_d),
\qquad |h|_{\mathfrak s}=\max_{1\le i\le d}|h_i|^{1/s_i},
\qquad S=s_1+\cdots+s_d.
$$

于是 $|D_\lambda h|_{\mathfrak s}=\lambda|h|_{\mathfrak s}$，且 $D_\lambda$ 的行列式为 $\lambda^S$。对多重指标 $k\in\mathbb N_0^d$，写 $h^k=\prod_i h_i^{k_i}$、$k!=\prod_i k_i!$，有

$$
(D_\lambda h)^k=\lambda^{|k|_{\mathfrak s}}h^k,
\qquad |k|_{\mathfrak s}=\sum_i s_i k_i.
$$

向量和多重指标使用同一个下标，但前者是位移的尺度，后者是单项式的次数。对时空变量 $(t,x)\in\mathbb R^2$，取 $\mathfrak s=(2,1)$，则单项式 $t$ 和 $x^2$ 都是二阶，$tx$ 是三阶。

测试函数 $\varphi$ 取自 $C_c^\infty(\mathbb R^d)$。在点 $x$ 处以尺度 $\lambda$ 观察，用

$$
\varphi_x^\lambda(z)=\lambda^{-S}\varphi(D_{\lambda^{-1}}(z-x)).
$$

若 $\varphi$ 支撑在 $|z|_{\mathfrak s}\le1$ 内，则 $\varphi_x^\lambda$ 支撑在 $|z-x|_{\mathfrak s}\le\lambda$ 内。换元 $z=x+D_\lambda w$ 得 $\|\varphi_x^\lambda\|_{L^1}=\|\varphi\|_{L^1}$，所以缩小窗口时，测试的质量保留。特别地，

$$
\int_{\mathbb R^d}(z-x)^k\varphi_x^\lambda(z)\,\mathrm dz
=\lambda^{|k|_{\mathfrak s}}\int_{\mathbb R^d}w^k\varphi(w)\,\mathrm dw.
$$

这里积分可能为零，例如某个方向的次数为奇数而测试函数关于这个方向为偶。次数规定的是尺度上界。若要读出该次的贡献，还需要一个与该单项式矩配对不为零的测试。

## 1.2　从分次符号到实空间模型

设 $A\subseteq\mathbb R$ 包含 $0$、有下界，并与每个紧区间只有有限个交点。设 $T=\bigoplus_{\alpha\in A}T_\alpha$ 是实 Banach 层的代数直和，其中 $T_0=\mathbb R\mathbf1$。每个元素只有有限个非零分量，记 $\tau_\alpha$ 为第 $\alpha$ 层投影，$\|\tau_\alpha\|_\alpha$ 为该层的范数。对 $b\in\mathbb R$，记 $T_{<b}=\bigoplus_{\alpha<b}T_\alpha$，空直和是零空间。

**正则结构** $(A,T,G)$ 还包含结构群 $G$，即 $T$ 的一组可逆线性变换，在复合下成群。要求每个 $\Gamma\in G$ 固定 $\mathbf1$，且对 $\tau\in T_\alpha$ 有 $\Gamma\tau-\tau\in T_{<\alpha}$。换中心在原来的层保留系数，可以改变更加低阶的层。

用 $\mathcal D'(\mathbb R^d)$ 表示实分布空间。这里分布是 $C_c^\infty(\mathbb R^d)$ 上的线性泛函，且对每个支撑紧集 $K$，存在有限整数 $m\ge0$ 和常数 $C$，使

$$
|\langle u,\psi\rangle|\le C\max_{|j|_1\le m}\|\partial^j\psi\|_\infty
\quad\text{当 }\operatorname{supp}\psi\subseteq K.
$$

这使在公共紧支撑内逐阶导数一致收敛的测试函数可以在分布配对中取极限。局部可积函数 $g$ 对应分布 $\langle g,\psi\rangle=\int g(z)\psi(z)\,\mathrm dz$。

**模型** $(\Pi,\Gamma)$ 包含线性映射 $\Pi_x\colon T\to\mathcal D'(\mathbb R^d)$ 和换基点算子 $\Gamma_{xy}\in G$。$\Gamma_{xy}$ 把以 $y$ 为基点的符号表达转到以 $x$ 为基点。要求 $\Pi_x\mathbf1=1$，且对所有 $x,y,z\in\mathbb R^d$，

$$
\Gamma_{xx}=\mathrm{Id},
\qquad \Gamma_{xy}\Gamma_{yz}=\Gamma_{xz},
\qquad \Pi_y=\Pi_x\Gamma_{xy}.
$$

模型还须符合缩放。取整数 $r>\max(0,-\min A)$，记 $\mathcal B^r$ 为支撑在 $|z|_{\mathfrak s}\le1$ 内、满足 $\max_{|j|_1\le r}\|\partial^j\varphi\|_\infty\le1$ 的光滑测试函数。对每个紧集 $K$ 和有限上界 $b$，要求存在一个共同常数 $C_{K,b}$，使对 $x,y\in K$、$\alpha\in A$ 且 $\alpha<b$、$\tau\in T_\alpha$，

$$
\begin{aligned}
|\langle\Pi_x\tau,\varphi_x^\lambda\rangle|
&\le C_{K,b}\lambda^\alpha\|\tau\|_\alpha
&&(\varphi\in\mathcal B^r,\ 0<\lambda\le1),\\
\|(\Gamma_{xy}\tau)_\beta\|_\beta
&\le C_{K,b}|x-y|_{\mathfrak s}^{\alpha-\beta}\|\tau\|_\alpha
&&(\beta\in A,\ \beta<\alpha,\ 0<|x-y|_{\mathfrak s}\le1).
\end{aligned}
$$

重合基点处换基点算子是单位元，所以下层分量为零。第一条在一个中心检验符号的大小，第二条检验换中心后低阶项的大小。若少了 $\Pi_y=\Pi_x\Gamma_{xy}$，两条大小估计不能保证两个中心描述的是同一个局部对象。

## 1.3　平移如何实现成真正的模型

取整数 $N\ge0$，令 $X=(X_1,\ldots,X_d)$ 为形式变量。以 $|k|_{\mathfrak s}\le N$ 的单项式 $X^k$ 为基，并按次数分层。每层以基上的系数绝对值之和为范数，次数集合只取实际出现的次数。空间由全部这些层的直和组成。对位移 $h\in\mathbb R^d$，令形式平移算子 $\Gamma_h$ 作用为 $\Gamma_h p(X)=p(X+h)$。

**命题 1.1（截断多项式模型）。** 上述分层空间和平移算子给出正则结构。下列公式定义其模型

$$
(\Pi_x p)(z)=p(z-x),\qquad \Gamma_{xy}=\Gamma_{x-y}.
$$

此处 $\Pi_x p$ 通过局部可积函数视为分布。

**证明。** 二项式公式给出

$$
\Gamma_h X^k=\sum_{\ell\le k}\binom{k}{\ell}h^{k-\ell}X^\ell .
$$

$\ell\le k$ 指逐坐标比较，且 $\binom{k}{\ell}=\prod_i\binom{k_i}{\ell_i}$。最高次项为 $X^k$，其余项的加权次数严格较低，故平移保持截断空间。算子满足 $\Gamma_h\Gamma_j=\Gamma_{h+j}$，有单位元 $\Gamma_0$、逆元 $\Gamma_{-h}$，并固定常数。因而 $\Gamma_{xy}\Gamma_{yz}=\Gamma_{xz}$。另一方面 $(\Pi_x\Gamma_{xy}p)(z)=p(z-x+(x-y))=p(z-y)$，给出模型相容性。

若 $p$ 属于次数 $\alpha$ 的层，用 1.1 节的缩放换元并对单项式求和，得到

$$
|\langle\Pi_xp,\varphi_x^\lambda\rangle|
\le 2^d\lambda^\alpha\|p\|_\alpha .
$$

在测试函数的支撑上，$|w_i|\le1$ 且 $|\varphi(w)|\le1$，支撑的体积至多 $2^d$。对平移后的 $\beta$ 层，每个有贡献的 $X^\ell$ 满足 $|\ell|_{\mathfrak s}=\beta$，从而 $|h^{k-\ell}|\le |h|_{\mathfrak s}^{\alpha-\beta}$。由 $\sum_{\ell\le k}\binom{k}{\ell}=2^{|k|_1}\le2^N$，再对 $p$ 的系数求和得

$$
\|(\Gamma_hp)_\beta\|_\beta\le2^N |h|_{\mathfrak s}^{\alpha-\beta}\|p\|_\alpha .
$$

两个常数都可取为与中心无关。若 $N=0$，所有表达式是常数，结构群只含单位元，低层估计没有待检的分量。

例如在尺度 $(2,1)$ 下，以 $U,V$ 分别表示形式时间和空间变量。$\Gamma_{(\eta,\zeta)}V^2=V^2+2\zeta V+\zeta^2$。空间进度 $\zeta$ 在加权单位下是一阶，所以由二阶项降为一阶项时，系数正好带一个一阶因子。对 $U$，平移给出 $U+\eta$，一次降到常数层的系数是二阶的。两个符号同层，降低到各层的方式可以不同。

## 1.4　Taylor 余项如何传到每一层

取整数 $m$ 满足 $0\le m\le N$，设 $f\in C^{m+1}(\mathbb R^d)$。在每个点 $x$ 保存加权次数至多 $m$ 的 Taylor 系数，记为

$$
F(x)=\sum_{|k|_{\mathfrak s}\le m}\frac{\partial^k f(x)}{k!}X^k .
$$

试着从 $y$ 的多项式预测 $x$ 的各个系数。先用 $\Gamma_{xy}$ 改写中心，再分别比较。低阶系数让人容易察觉移动误差，高阶系数能被预测的精度则相应较低。

**命题 1.2（加权 Taylor 余项与换中心误差）。** 对每个紧集 $K\subset\mathbb R^d$，存在常数 $C$，使对 $x,y,z\in K$、$|z-x|_{\mathfrak s}\le1$ 及 $|x-y|_{\mathfrak s}\le1$，有

$$
\begin{aligned}
|f(z)-(\Pi_x F(x))(z)|
&\le C|z-x|_{\mathfrak s}^{m+1},\\
\|(F(x)-\Gamma_{xy}F(y))_\beta\|_\beta
&\le C|x-y|_{\mathfrak s}^{m+1-\beta}
\qquad(\beta\in A,\ \beta\le m).
\end{aligned}
$$

**证明。** 设 $v=z-x$。对 $u\mapsto f(x+uv)$ 作以 $u=0$ 为中心的 $m$ 阶一元 Taylor 展开。其第 $j$ 阶导数是 $\sum_{|k|_1=j}(j!/k!)\partial^k f(x+uv)v^k$，所以获得普通总次数至多 $m$ 的多元展开。在线段所在的紧集上，余项由常数乘 $(\sum_i |v_i|)^{m+1}$ 控制。因 $|v|_{\mathfrak s}\le1$ 且 $s_i\ge1$，有 $\sum_i|v_i|\le d|v|_{\mathfrak s}$。删去普通展开中 $|k|_{\mathfrak s}>m$ 的项，每个删掉的项也由常数乘 $|v|_{\mathfrak s}^{m+1}$ 控制，因为加权次数为整数，且 $|v^k|\le |v|_{\mathfrak s}^{|k|_{\mathfrak s}}$。加权次数至多 $m$ 的项没有在普通展开中漏掉，因为 $|k|_1\le|k|_{\mathfrak s}$。由此得第一式。所需的导数上界可统一取在 $K+[-1,1]^d$ 上。

若 $|\ell|_{\mathfrak s}=\beta\le m$，展开 $\Gamma_{xy}F(y)$ 后，$X^\ell$ 的系数是

$$
\frac{1}{\ell!}\sum_{|j|_{\mathfrak s}\le m-\beta}
\frac{\partial^{\ell+j} f(y)}{j!}(x-y)^j .
$$

这是 $\partial^\ell f$ 的加权 Taylor 展开除以 $\ell!$。应用刚证明的第一式，把截止次数改为 $m-\beta$。所需的普通导数最高阶为 $|\ell|_1+m-\beta+1\le m+1$。所以该系数与 $\partial^\ell f(x)/\ell!$ 的差由常数乘 $|x-y|_{\mathfrak s}^{m+1-\beta}$ 控制。在第 $\beta$ 层对有限个系数求和得到第二式。位移为零时两条余项都为零。

对 $f(t,x)=e^t\cos x$ 取尺度 $(2,1)$、$m=2$，在 $(a,b)$ 的表达式是

$$
e^a\left(\cos b-\sin b\,V+\cos b\,U-\tfrac12\cos b\,V^2\right).
$$

在时间位移至多 $\lambda^2$、空间位移至多 $\lambda$ 的窗口内，遗漏的时间与空间混合项的加权次数至少为三，纯时间平方项的加权次数为四。命题 1.2 给出统一的 $O(\lambda^3)$ 误差。当局部表达式由分布符号给出时，逐点值一般无从读取。对同样的换中心误差，可改用缩放后的测试函数问这些表达式能否给出一个共同的分布。

## 习题

<div data-mb-exercise="reg-01-01">

**1.1　配对保留尺度。** 取 $\mathfrak s=(2,1)$，证明 $(z_1-x_1)(z_2-x_2)$ 和 $\varphi_x^\lambda$ 的配对是 $\lambda^3$ 乘一个与中心无关的量。给出一个使这个因子非零的光滑紧支撑测试，并解释为什么把测试函数选为对第一个坐标偶对称时恰好读到零。

</div>

<div data-mb-exercise="reg-01-02">

**1.2　逐层检查平移。** 时间、空间形式变量分别为 $U,V$，尺度为 $(2,1)$。把 $\Gamma_{(\eta,\zeta)}(UV^2)$ 的各项按次数分组。在 $\max(\sqrt{|\eta|},|\zeta|)\le\lambda$ 下，分别给出 $0,1,2,3$ 层范数的界。

</div>

<div data-mb-exercise="reg-01-03">

**1.3　时间项遗漏在哪一阶。** 在 $(2,1)$ 尺度下，以点 $x=(a,b)$ 为中心观察 $f(t,y)=t$。算出其加权一次截断，证明误差在尺度 $\lambda$ 的窗口中一般不能做到 $O(\lambda^3)$，且选择合适的固定测试也能读到同样的误差阶。

</div>

<div data-mb-exercise="reg-01-04">

**1.4　Taylor 预测的分层误差。** 取 $f(t,x)=tx+x^3$、尺度 $(2,1)$ 和 $m=2$。在 $(a,b)$ 写出 $F$，再对基点位移 $h=(\eta,\zeta)$ 求出 $F((a,b)+h)-\Gamma_hF(a,b)$ 的各层。检查各层分别能达到命题 1.2 的幂次。

</div>

<div data-mb-exercise="reg-01-05">

**1.5　一个可结合但失配的换中心法。** 对线性映射 $C\colon\mathbb R^d\to\mathbb R^d$，试用 $\Gamma^C_{xy}p(X)=p(X+C(x-y))$，仍令 $\Pi_xp(z)=p(z-x)$。证明三个中心的算子复合恒等式成立。若截断保留全部坐标符号，证明模型的代数相容性要求 $C=\mathrm{Id}$。再在尺度 $(2,1)$ 下取 $C(\eta,\zeta)=(\eta+\zeta,\zeta)$，说明哪个模型大小估计也会失效。

</div>
