# 第二章　一条伴随方程怎样给出每处的用力上限

改变一点分布力会影响整个目标偏差。如果每次都为一个小扰动重解状态方程，再比较成本，就很难辨认哪一处还值得加力。伴随方程把全区间的状态偏差送回控制所处的空间。于是一个函数就能告诉我们，在哪些位置最优控制应停在上限、下限，或恰好位于二者之间。若某处已经达到上限且仍高于下限，最优性比较就只需考虑还能实际施加的减力方向。

## 2.1 将状态误差送回控制空间

沿用[第一章](01_weak_elliptic_state_and_optimal_control.md)的 $H,V,\mathfrak a,S,f,y_d,\alpha$。给定 $u\in H$，令 $y=y(u)=S(f+u)$。伴随 $p=p(u)\in V$ 定义为

$$
\mathfrak a(v,p)=(y-y_d,v)_H\qquad(v\in V).
$$

由状态算子和 $\mathfrak a$ 的对称性，$p=S(y-y_d)$ 存在且唯一。它的载荷是状态偏差，边界条件仍由 $V$ 给定。

**命题 2.1（伴随梯度与精确余项）。** 将 $J$ 定义在整个 $H$ 上。对所有 $u,h\in H$，

$$
J(u+h)-J(u)=(\alpha u+p(u),h)_H+
\frac12\bigl(\|Sh\|_H^2+\alpha\|h\|_H^2\bigr).
$$

因此 $J$ 在 $H$ 上 Fréchet 可微，梯度为 $\nabla J(u)=\alpha u+p(u)$。

**证明。** 由状态方程，控制扰动 $h$ 产生状态差 $Sh$。将其代入两个平方范数并展开，线性项为 $(y-y_d,Sh)_H+\alpha(u,h)_H$。伴随方程与载荷 $h$ 的状态方程给

$$
(y-y_d,Sh)_H=\mathfrak a(Sh,p)=(h,p)_H .
$$

这样得到所述等式。由于 $S$ 有界，余项绝对值至多 $\frac12(\|S\|^2+\alpha)\|h\|_H^2$，故一阶线性项给出了 Fréchet 导数。

**定理 2.2（约束下的最优性条件）。** 对任意非空闭凸集 $C\subseteq H$，可行控制 $u_*$ 最优当且仅当

$$
(\alpha u_*+p(u_*),v-u_*)_H\geq0\qquad(v\in C).
$$

**证明。** 若 $u_*$ 最优，$u_*+\theta(v-u_*)$ 对 $0\leq\theta\leq1$ 可行。由命题 2.1 写成本差，除以 $\theta>0$ 后令 $\theta\downarrow0$，得到所述不等式。反过来，在命题 2.1 中取 $h=v-u_*$，此不等式使一阶项非负，而二次项非负。因此 $J(v)\geq J(u_*)$，所以 $u_*$ 最优。

## 2.2 把变分不等式变成局部截断

给定 $\ell,r\in L^\infty(I;\mathbb R)$、$\ell\leq r$ 几乎处处，令 $C=\{u\in H:\ell\leq u\leq r\text{ 几乎处处}\}$。它包含 $\ell$，且逐点区间的凸性给出 $C$ 的凸性。对 $z\in H$，定义

$$
P_C z(x)=\max\{\ell(x),\min\{r(x),z(x)\}\}.
$$

其中逐点运算都按几乎处处等价类理解。该函数属于 $C$，且 $P_C$ 在 $H$ 范数中为 $1$-Lipschitz，因为对每个固定的上下限，此标量截断函数为 $1$-Lipschitz。又因 $C$ 正是连续映射 $P_C$ 的不动点集，$C$ 是闭集。

**命题 2.3（盒投影与最优控制公式）。** 对 $w\in C$ 和 $z\in H$，下列等价。

$$
w=P_Cz
\qquad\Longleftrightarrow\qquad
(z-w,v-w)_H\leq0\quad\text{对所有 }v\in C .
$$

因此盒约束下的唯一最优控制满足

$$
u_*=P_C\bigl(-p(u_*)/\alpha\bigr).
$$

**证明。** 若 $w=P_C z$，在未截断处 $z-w=0$。若 $z<\ell$，则 $w=\ell$，所以 $z-w<0$ 且 $v-w\geq0$。若 $z>r$，则 $w=r$，两因子的符号恰好反过来。因此逐点 $(z-w)(v-w)\leq0$，积分后得所需不等式。反过来，令 $w_0=P_C z$。给定 $w$ 满足右侧不等式，用 $v=w_0$ 测试得 $(z-w,w_0-w)_H\leq0$。而 $w_0$ 的不等式用 $v=w$ 测试给 $(z-w_0,w_0-w)_H\geq0$。相减得 $\|w_0-w\|_H^2\leq0$，故 $w=w_0$。在定理 2.2 中用 $z=-p(u_*)/\alpha$，乘以 $-\alpha$ 恰变成此投影条件，得公式。

## 2.3 反复解状态与伴随，什么时候收敛

从任意 $u_0\in C$ 出发，可先求状态和伴随，再更新

$$
u_{n+1}=P_C\bigl(u_n-\gamma(\alpha u_n+p(u_n))\bigr).
$$

每一步都保留盒约束。下面的估计只用状态算子的范数给出一种足够小的步长。这里的每一次状态和伴随求解都是精确的弱方程求解。

**定理 2.4（投影迭代的收敛）。** 令 $L=\alpha+\|S\|_{H\to H}^2$。若 $0<\gamma<2\alpha/L^2$，则对所有 $n\geq0$，

$$
\|u_n-u_*\|_H\leq q^n\|u_0-u_*\|_H,\qquad
q=\sqrt{1-2\gamma\alpha+\gamma^2 L^2}<1 .
$$

**证明。** 把梯度记为 $G(u)=\alpha u+p(u)$。由 $p(u)=S(S(f+u)-y_d)$，有 $G(u)-G(v)=(\alpha I+S^2)(u-v)$。对 $B=\alpha I+S^2$，既有 $\|B\|\leq L$，也有 $(Bw,w)_H=\alpha\|w\|_H^2+\|Sw\|_H^2\geq\alpha\|w\|_H^2$，因为 $S$ 自伴。故

$$
\|w-\gamma Bw\|_H^2
=\|w\|_H^2-2\gamma(Bw,w)_H+\gamma^2\|Bw\|_H^2
\leq (1-2\gamma\alpha+\gamma^2L^2)\|w\|_H^2.
$$

其中 $L\geq\alpha$ 给平方根内非负。另一方面，定理 2.2 和命题 2.3 说明 $u_*=P_C(u_*-\gamma G(u_*))$，因为 $(u_*-\gamma G(u_*)-u_*,v-u_*)_H\leq0$ 对所有 $v\in C$ 成立。使用 $P_C$ 的 $1$-Lipschitz 性，比较一次从 $u_n$ 和从 $u_*$ 出发的更新，即得 $\|u_{n+1}-u_*\|_H\leq q\|u_n-u_*\|_H$。反复应用便得到结论。

## 2.4 一个能标出用力上限的目标

取 $c=f=0$、$\alpha=1$、$0\leq u\leq1$。用制造解的方式给定目标，先写出

$$
p_*=-2\sin(\pi x),\qquad
u_*=\min\{1,2\sin(\pi x)\},\qquad
y_d=S u_*+2\pi^2\sin(\pi x).
$$

定义 $y_*=Su_*$。因为 $S(\pi^2\sin(\pi x))=\sin(\pi x)$，所以 $p_*=S(y_*-y_d)$，确为 $u_*$ 的伴随。又有 $u_*=P_C(-p_*)$，故 $u_*$ 的最优性由命题 2.3 得到。在 $[1/6,5/6]$ 上 $\sin(\pi x)\geq1/2$，控制取上限 $1$。其两侧的内部点上，控制和上下限之间都有距离。

也可以用这个例子检查一种简单但会失效的做法。令 $u_{\mathrm{free}}$ 为同一问题去掉盒约束后的最优控制。若把它截断便得到 $u_*$，则在 $u_*<1$ 且 $u_*>0$ 的区间上必有 $u_{\mathrm{free}}=u_*$，在 $u_*=1$ 的区间上必有 $u_{\mathrm{free}}\geq u_*$。令 $w=u_{\mathrm{free}}-u_*$，则 $w\geq0$ 且在两侧的开区间为零。另一方面，$G(u_{\mathrm{free}})=0$，而 $G(u_*)=u_*+p_*$，故

$$
(I+S^2)w=-G(u_*)=\bigl(2\sin(\pi x)-1\bigr)_+.
$$

右侧非零，所以 $w$ 非零。第一章格林核的严格正性使 $S^2w$ 在每个内点都严格为正。这与 $w=0$ 的两侧区间上右侧为零矛盾。因此，盒公式中的截断对象必须用最优状态的伴随。先求无约束最优控制再把它截断，在这个模型中会给出另一条控制。

## 习题

<div data-mb-exercise="elliptic-control-02-01">

**2.1** 令 $G_*=\alpha u_*+p(u_*)$。从盒投影公式推导逐点条件：在 $\ell<u_*<r$ 上 $G_*=0$，在 $u_*=\ell<r$ 上 $G_*\geq0$，在 $u_*=r>\ell$ 上 $G_*\leq0$。当 $\ell=r$ 时说明投影公式对 $G_*$ 还有没有符号要求。

</div>

<div data-mb-exercise="elliptic-control-02-02">

**2.2** 取 $\alpha=1$，仅用 $\|S\|\leq1$ 给出定理 2.4 的一个可用步长。如果 $\gamma=1/4$，给出明确的收敛因子上界。

</div>

<div data-mb-exercise="elliptic-control-02-03">

**2.3** 取 $c=f=0$、$\alpha=1$ 和盒 $[-1,1]$。指定伴随 $p_*(x)=2\sin(2\pi x)$，用伴随与投影等式构造相应目标 $y_d$，使其确为最优伴随。写出控制达到两个盒边界的区间。

</div>

<div data-mb-exercise="elliptic-control-02-04">

**2.4** 同一 $S,f,\alpha,C$ 下，目标从 $y_{d,1}$ 换成 $y_{d,2}$，对应最优控制为 $u_1,u_2$。证明

$$
\|u_1-u_2\|_H\leq \frac{\|S\|}{\alpha}\|y_{d,1}-y_{d,2}\|_H .
$$

</div>

<div data-mb-exercise="elliptic-control-02-05">

**2.5** 取 $c=f=0$，约束 $0\leq u\leq1$，$\alpha>0$。若 $y_d=-\sin(\pi x)$，证明最优控制为零。若将目标换成 $y_d=\sin(\pi x)$，证明零控制不再最优。

</div>
