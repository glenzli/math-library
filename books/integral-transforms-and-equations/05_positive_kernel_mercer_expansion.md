# 第五章　何时能把连续核按特征函数一致展开

上一章的 Green 核在 $x=t$ 处有一道折痕，但它仍然连续。若按特征函数把它展开，前几个光滑项能不能同时逼近所有源点的响应？仅知道积分算子在 $L^2$ 中有谱表示还不够：算子作用下的误差小，并不直接给出核在每个点的误差。连续性和一个关于二次型的符号条件，足以把这两种结论接起来。

## 5.1 正性要对所有输入检验

设 $I=[a,b]$、$a<b$，取实 Hilbert 空间 $H=L^2(I)$，内积为普通积分。$K:I^2\to\mathbb R$ 连续且对称，记
$$
(\mathcal K f)(x)=\int_a^b K(x,t)f(t)\,dt .
$$
按命题 3.2，平移积分区间不改变其证明，$\mathcal K$ 有界、紧、自伴，并将 $H$ 映到连续函数（取其连续代表）。

**定义与命题 5.1（正半定核）。** 称 $K$ 正半定，如果 $\langle\mathcal Kf,f\rangle\ge0$ 对所有 $f\in H$ 成立。此条件等价于：对任意 $m\ge1$、点 $x_1,\dots,x_m\in I$ 和实数 $c_1,\dots,c_m$，
$$
\sum_{i,j=1}^m c_i c_j K(x_i,x_j)\ge0 .
$$

**证明。** 先假定有限求和总非负。对连续的 $f$，取同一个区间分割用于两重积分，每段选一点 $x_i$，令 $c_i=f(x_i)$ 乘以第 $i$ 段的长度。对应的和是被积函数 $K(x,t)f(x)f(t)$ 的 Riemann 和，随网格变细收敛为二次型，故极限非负。连续函数在 $L^2(I)$ 中稠密，且二次型由有界算子给出，故推广至所有 $f\in H$。

反向若算子的二次型非负，对每个点 $x_i$ 取 $I\cap[x_i-\epsilon,x_i+\epsilon]$ 的示性函数再除以该区间的长度，得到积分为 $1$ 的函数 $\eta_{i,\epsilon}\in H$。把 $f_\epsilon=\sum_i c_i\eta_{i,\epsilon}$ 代入二次型。其中第 $i,j$ 项是 $c_ic_j$ 乘上 $K$ 在相应小矩形内的平均值。由连续性，每项趋于 $c_ic_jK(x_i,x_j)$，故有限求和非负。这个办法对边界点和重合点也适用。

$K(x,t)\ge0$ 对每一对点成立，并不保证上述条件：允许 $c_i$ 有正有负。反过来，形如 $K(x,t)=h(x)h(t)$ 的秩一核总是正半定，即使 $h$ 会变号。

## 5.2 紧算子先给出哪些方向

**引理 5.2（正紧算子的谱方向）。** 设 $B$ 是实 Hilbert 空间上的紧自伴算子，且 $\langle Bu,u\rangle\ge0$ 对所有 $u$ 成立。存在有限或可数个标准正交向量 $e_j$，满足 $Be_j=\lambda_j e_j$、$\lambda_j>0$。按非增顺序编号，重复计入重数。若无限多个，则 $\lambda_j\to0$。它们的闭线性张成空间是 $(\ker B)^\perp$。$B=0$ 时序列为空。

**证明。** 记 $Q(u)=\langle Bu,u\rangle$。把 $Q(u+sv)\ge0$ 看成关于实变量 $s$ 的二次多项式，得 $|\langle Bu,v\rangle|^2\le Q(u)Q(v)$；若二次系数为零，线性项也必须为零。因此 $r=\sup_{\|u\|=1} Q(u)$ 等于 $\|B\|$：一边由 $Q(u)\le\|B\|$，另一边用上述不等式对单位 $u,v$ 取上确界。非零时 $r>0$。若单位向量 $u_n$ 满足 $Q(u_n)\to r$，则
$$
\|Bu_n-r u_n\|^2\le 2r(r-Q(u_n))\longrightarrow0 .
$$
紧性使 $Bu_n$ 有收敛子列，同一子列的 $u_n$ 也收敛，极限 $e$ 为单位向量且 $Be=re$。

在已选向量的正交补上重复这个步骤；自伴性保证每次限制到的不变子空间仍有自伴的正紧算子。若有限步后限制为零，就已得到要求的空间分解。若取出无限列而特征值没有趋于零，则存在两两距离有统一正下界的子列 $\lambda_j e_j$，违反紧性。最后，若 $u$ 与所有 $e_j$ 正交，则对每个 $N$，限制算子的范数给出 $\|Bu\|\le\lambda_{N+1}\|u\|$，故 $Bu=0$。反向由 $\lambda_j\langle u,e_j\rangle=\langle Bu,e_j\rangle$ 立即得到。证毕。

对于 $\mathcal K$，每个 $\lambda_j>0$ 的特征函数从现在起总取连续代表 $\lambda_j^{-1}\mathcal K e_j$。因此单个谱项可以逐点求值。但一般的 $L^2$ 正交级数只能在范数中收敛，要控制核的对角线还需要别的办法。

## 5.3 用同一个内积同时描述两个点

**定理 5.3（连续正半定核的 Mercer 展开）。** 对命题 5.1 的连续、对称、正半定核，取引理 5.2 的正特征值和特征函数，则
$$
K(x,t)=\sum_j\lambda_j e_j(x)e_j(t)\qquad(x,t\in I).
$$
级数绝对且一致收敛，更精确地说，尾项绝对值之和在 $I^2$ 上一致趋于零。设 $K_N$ 为取前 $N$ 项所得的核（有限秩时可取全部项），则
$$
\begin{aligned}
\|K-K_N\|_\infty&=\max_{x\in I}\left(K(x,x)-\sum_{j\le N}\lambda_j e_j(x)^2\right),\\
\sum_j\lambda_j&=\int_a^b K(x,x)\,dx .
\end{aligned}
$$
这里的范数取遍 $I^2$，和为空时按零处理。

**证明。** 给每个点 $x$ 一个形式向量 $\Phi_x$，先在它们的有限线性组合上规定双线性积 $\langle\Phi_x,\Phi_t\rangle=K(x,t)$。命题 5.1 说明平方长度非负。与引理 5.2 中同样的二次多项式论证说明，平方长度为零的向量与所有向量正交；取商再完备化，得到实 Hilbert 空间 $E$。仍用 $\Phi_x$ 表示点所对应的向量。此时
$$
\|\Phi_x-\Phi_t\|^2=K(x,x)+K(t,t)-2K(x,t),
$$
所以 $x\mapsto\Phi_x$ 在 $E$ 中连续，且 $\Phi(I)$ 是紧集。

定义 $J:E\to H$ 为 $(Jv)(x)=\langle v,\Phi_x\rangle$。它有连续代表，且 $\|Jv\|_2\le\sqrt{b-a}\,\max_x\|\Phi_x\|\,\|v\|$。若 $Jv=0$ 在 $H$ 中成立，则它的连续代表因几乎处处为零而处处为零；有限线性组合在 $E$ 中稠密，所以 $v=0$。由 Hilbert 空间的有界线性泛函表示，$J$ 有伴随 $J^*$。逐点计算
$$
(JJ^*f)(x)=\langle J^*f,\Phi_x\rangle
=\langle f,J\Phi_x\rangle_H
=\int_a^b K(x,t)f(t)\,dt .
$$
因此 $\mathcal K=JJ^*$。

令 $h_j=J^*e_j/\sqrt{\lambda_j}$。由 $JJ^*e_j=\lambda_j e_j$ 可知 $(h_j)$ 标准正交，并且 $Jh_j=\sqrt{\lambda_j}e_j$。若 $v\perp h_j$ 对所有 $j$ 成立，则 $Jv\perp e_j$，由引理 5.2 得 $Jv\in\ker\mathcal K$。于是
$$
\|J^*Jv\|^2=\langle\mathcal K(Jv),Jv\rangle_H=0,\qquad
\|Jv\|_2^2=\langle v,J^*Jv\rangle=0 .
$$
由 $J$ 单射知 $v=0$，所以 $(h_j)$ 在 $E$ 中完备。又因连续代表的唯一性，
$$
\langle\Phi_x,h_j\rangle=\sqrt{\lambda_j}e_j(x)\qquad\text{对所有 }x\in I .
$$

记 $P_N$ 为到前 $N$ 个 $h_j$ 的正交投影。内积的展开先给出逐点公式。令
$$
r_N(x)=\|\Phi_x-P_N\Phi_x\|^2=K(x,x)-\sum_{j\le N}\lambda_j e_j(x)^2 .
$$
完备性给出 $\Phi_x-P_N\Phi_x\to0$；收敛还对 $x$ 一致。事实上，可在紧集 $\Phi(I)$ 中选一个有限 $\epsilon$ 网。对充分大的 $N$，网点的投影余量都不超过 $\epsilon$。$v\mapsto v-P_Nv$ 是压缩算子，故任何 $\Phi_x$ 的余量不超过 $2\epsilon$。对两个点用级数的 Cauchy–Schwarz 不等式，
$$
\sum_{j>N}|\lambda_j e_j(x)e_j(t)|\le\sqrt{r_N(x)r_N(t)} .
$$
这证明绝对值尾和的一致收敛。将 $x=t$ 取在 $r_N$ 的最大值处，又使 $|K(x,t)-K_N(x,t)|$ 达到该上界，得到精确的核误差公式。最后在对角线上逐项积分（已知一致收敛），用 $\int e_j^2=1$ 得到迹等式。

## 5.4 从一根两端固定的弦读出迹

**例题 5.4（Dirichlet 逆的正弦级数）。** 在 $[0,1]$ 上取 $p=1,q=0$。第四章给出的核是 $G(x,t)=\min(x,t)-xt$，并由能量恒等式知其正半定。若 $\mathcal G e=\lambda e$、$\lambda>0$，则 $e$ 有连续代表；再由定理 4.2 得 $e\in C^2$，满足 $-e''=\lambda^{-1}e$ 且两端为零。解这个初值方程并施加右端条件，得到
$$
\lambda_n=\frac1{n^2\pi^2},\qquad e_n(x)=\sqrt2\sin(n\pi x),\qquad n=1,2,\ldots .
$$
反过来，$u=\lambda_n e_n$ 确实是 $Lu=e_n$ 的唯一零端点解，所以没有把微分方程允许的模态误当成别的算子的模态。定理 5.3 给出
$$
\min(x,t)-xt=\frac2{\pi^2}\sum_{n=1}^\infty \frac{\sin(n\pi x)\sin(n\pi t)}{n^2}.
$$
从第 $N+1$ 项开始，绝对尾和不超过 $\frac{2}{\pi^2}\int_N^\infty s^{-2}\,ds=\frac{2}{\pi^2N}$。由对角线积分 $\int_0^1x(1-x)\,dx=1/6$，还得到 $\sum_{n\ge1}n^{-2}=\pi^2/6$。展开证明只用了紧正算子的谱构造，不必预先假定正弦系完备。核值的一致收敛也没有抹平对角线的导数跳变；练习 5.5 会用这一点检验逐项求导的限制。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（核值不负不是正半定）。** 在 $[0,1]$ 上取 $K(x,t)=x+t$。用两个点的矩阵和一个连续的 $f$ 分别验证 $K$ 不是正半定核。再给出一个会取负值的正半定核。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（算子误差与核误差）。** 在 $[0,1]$ 上取
$$
K(x,t)=2+\frac34(2x-1)(2t-1).
$$
求全部非零特征值、标准化特征函数和迹。只保留首项时，分别求 $L^2\to L^2$ 的算子误差和 $I^2$ 上的核误差。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（换了右端边界，波数就变了）。** 在 $[0,1]$ 上取 $K(x,t)=\min(x,t)$。对 $w=\mathcal K f$ 直接验证 $-w''=f$（几乎处处）、$w(0)=0$、$w'(1)=0$，并证该核正半定。求其所有正特征值与标准化特征函数，从对角线积分得到奇数倒平方和。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（截断以后，解的稳定性）。** 取定理 5.3 的 $\mathcal K$ 与前 $N$ 项的算子 $\mathcal K_N$。给定 $\alpha\in\mathbb R$，假设 $1-\alpha\lambda_j\ne0$ 对所有正特征值成立，并令 $\delta=\inf(\{1\}\cup\{|1-\alpha\lambda_j|:j\})$。证 $\delta>0$，并证明
$$
\|(\operatorname{Id}-\alpha\mathcal K)^{-1}-(\operatorname{Id}-\alpha\mathcal K_N)^{-1}\|_{H\to H}
\le\frac{|\alpha|\lambda_{N+1}}{\delta}.
$$
尾部为空时取 $\lambda_{N+1}=0$。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（一致展开并非一致求导）。** 固定例题 5.4 中的源点 $t\in(0,1)$。证明有限和 $K_N(\cdot,t)$ 的普通导数不可能在 $[0,1]$ 上一致收敛。证明不能只引用“形式上导数级数的系数变大”，应指出统一极限会与什么性质冲突。

</div>
