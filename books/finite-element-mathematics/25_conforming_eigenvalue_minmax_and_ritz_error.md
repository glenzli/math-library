# 第二十五章　有限元算出的频率，为什么从上方接近真实频率

前面的有限元主要解决给定载荷下的方程：右端已知，求位移或者温度。另一个常见问题是寻找系统允许哪些自身形状与相应的频率，例如两端固定的弦或边缘固定的薄膜有哪些振型。此时右端不再外部指定，而是未知函数本身乘一个待求参数。有限元将这个无穷维的特征值问题变成刚度矩阵与质量矩阵的广义特征值问题。这里的关键不仅是矩阵可以计算，而是离散特征值在什么条件下会从一侧逼近真实特征值，以及为什么通常特征值误差会比对应的能量范数误差多一阶。这些结论都要区分保形近似、数值积分与边界条件的改变。

## 25.1 Dirichlet 特征值与 Rayleigh 商

设 $\Omega\subset\mathbb R^d$ 为非空有界 Lipschitz 区域，$V=H_0^1(\Omega)$，记
$$
 a(u,v)=\int_\Omega\nabla u\cdot\nabla v,\qquad
 (u,v)_0=\int_\Omega uv,
$$
以及 $\|u\|_a=\sqrt{a(u,u)}$、$\|u\|_0=\sqrt{(u,u)_0}$。Poincaré 不等式给能量范数与通常 $H_0^1$ 范数的等价性。Dirichlet Laplace 特征值问题的弱形式为寻找非零 $u\in V$ 及 $\lambda>0$，使
$$
 a(u,v)=\lambda(u,v)_0\qquad(v\in V).
$$
对应的 Rayleigh 商定义为 $\mathcal R(v)=a(v,v)/\|v\|_0^2$。

可以从普通的 Poisson 解算子解释其离散谱。对 $f\in L^2(\Omega)$，Lax–Milgram 定理给唯一的 $Tf\in V$ 满足 $a(Tf,v)=(f,v)_0$。将解视作 $L^2$ 元素，Rellich 紧嵌入给 $T:L^2\to L^2$ 为紧算子；利用两个弱方程互相检验，得 $(Tf,g)_0=a(Tf,Tg)=(f,Tg)_0$，所以它自伴且非负。由稠密性，$Tf=0$ 蕴含 $f=0$，而 $T$ 为正算子。

因此用紧自伴算子谱定理，可以选择完整的 $L^2$ 标准正交特征函数 $u_j$，使
$$
 Tu_j=\lambda_j^{-1}u_j,\qquad
 0<\lambda_1\le\lambda_2\le\cdots,\quad
 \lambda_j\longrightarrow\infty.
$$
特征值按重数重复计数。每个 $u_j$ 属于 $V$ 且满足弱特征方程。向量 $u_j/\sqrt{\lambda_j}$ 在能量空间内也是标准正交的，且完备：若某个 $v\in V$ 与其全部能量正交，则 $(v,u_j)_0=0$ 对全部 $j$ 成立，利用 $L^2$ 完备性可知 $v=0$。因此 Parseval 等式给
$$
 \|v\|_0^2=\sum_j |(v,u_j)_0|^2,\qquad
 a(v,v)=\sum_j\lambda_j |(v,u_j)_0|^2.
$$

**定理 25.1（极小极大原理）。** 第 $k$ 个 Dirichlet 特征值满足
$$
 \lambda_k=
 \min_{\substack{W\subset V\\\dim W=k}}\space
         \max_{v\in W\setminus\{0\}}\mathcal R(v).
$$

**证明。** 取 $W=\operatorname{span}(u_1,\ldots,u_k)$，由上述谱展开，该空间中 Rayleigh 商至多为 $\lambda_k$，而 $u_k$ 恰取得该上界。反过来，任意 $k$ 维子空间 $W$ 中存在非零 $v$ 与前 $k-1$ 个特征函数 $L^2$ 正交（在 $W$ 中施加至多 $k-1$ 个独立齐次线性条件）。谱展开给 $a(v,v)\ge\lambda_k\|v\|_0^2$，故该空间中最大值至少为 $\lambda_k$。由此得到等式。

## 25.2 保形有限元为什么只能给出上界

取保形有限元子空间 $V_h\subset V$，维数为 $N_h$。设所有刚度与质量积分都精确，选基函数 $\{\phi_i\}$，定义
$$
 K_{ij}=a(\phi_j,\phi_i),\qquad M_{ij}=(\phi_j,\phi_i)_0 .
$$
二矩阵均实对称正定，离散问题为
$$
 Kx=\lambda_h Mx .
$$
左、右作 $M^{-1/2}$ 变换，可以把它转成对称标准特征值问题。故存在 $M$ 正交归一的离散特征向量，特征值按递增排列 $\lambda_{1,h}\le\cdots\le\lambda_{N_h,h}$。

**定理 25.2（保形上界与嵌套单调性）。** 若 $1\le k\le N_h$，则 $\lambda_{k,h}\ge\lambda_k$。若 $V_h\subset V_H$（此处 $H$ 仅是另一个空间的标记，不代表网格大小数值），则
$$
 \lambda_k\le\lambda_{k,H}\le\lambda_{k,h}.
$$

**证明。** 在离散空间中同样具有极小极大原理
$$
 \lambda_{k,h}=\min_{\substack{W\subset V_h\\\dim W=k}}
                     \max_{v\in W\setminus\{0\}}\mathcal R(v).
$$
证明完全类似定理 25.1，也可直接用对称矩阵的极小极大公式。由于 $V_h\subset V$，离散的最小值只在较小的候选集合中取，因此不会小于 $\lambda_k$。若 $V_h\subset V_H$，则把候选集合扩大到 $V_H$ 之后最小值只能不增，得到第二式。

嵌套细化会使含有相同编号的离散特征值从上方不增；但两个不嵌套的近似空间各自虽都给出连续问题的上界，却不能仅凭上式比较它们之间的大小。质量积分如果做了近似处理，Rayleigh 商中的分母会改变，甚至连上界方向也不能直接从该定理推出。

## 25.3 用能量投影证明特征值的平方误差量级

记 $\Pi_h$ 为能量正交投影到 $V_h$，即 $a(u-\Pi_hu,v_h)=0$ 对所有 $v_h\in V_h$ 成立。固定编号 $k$，定义精确的前 $k$ 个模态张成空间 $E_k=\operatorname{span}(u_1,\ldots,u_k)$，并令
$$
 \eta_h=\sup_{\substack{u\in E_k\\\|u\|_0=1}}
                 \|u-\Pi_hu\|_a .
$$
这个量衡量整个目标谱空间在有限元空间中的最坏能量逼近误差，不只是某一个单独特征函数的逼近精度。

**定理 25.3（保形特征值的二次误差上界）。** 若 $2\eta_h^2<\lambda_1$，则
$$
 0\le\lambda_{k,h}-\lambda_k
 \le\lambda_k\frac{2\eta_h^2/\lambda_1}
                    {1-2\eta_h^2/\lambda_1}.
$$
特别地若 $\eta_h=O(h^p)$（固定 $k$），则 $\lambda_{k,h}-\lambda_k=O(h^{2p})$。

**证明。** 对 $u\in E_k$，令 $w=\Pi_h u$、$e=u-w$。由能量投影性质有 $\|e\|_a\le\eta_h\|u\|_0$ 与 $a(w,w)\le a(u,u)\le\lambda_k\|u\|_0^2$。关键是下估 $w$ 的质量范数，而不是只用三角不等式得到一阶误差。

因为 $T$ 把 $E_k$ 映射到自身，且 $\|Tu\|_0\le\lambda_1^{-1}\|u\|_0$，由能量正交性，
$$
 (u,e)_0=a(Tu,e)
 =a(Tu-\Pi_hTu,e)
 \le\frac{\eta_h^2}{\lambda_1}\|u\|_0^2.
$$
所以
$$
 \|w\|_0^2=\|u-e\|_0^2
 \ge\left(1-\frac{2\eta_h^2}{\lambda_1}\right)\|u\|_0^2 .
$$
右侧系数为正，从而 $\Pi_h$ 在 $E_k$ 上单射，$\Pi_h(E_k)$ 是一个 $k$ 维离散子空间。对其非零元素，利用前面的能量上界和这条质量下界，
$$
 \mathcal R(w)\le
 \frac{\lambda_k}{1-2\eta_h^2/\lambda_1}.
$$
将此子空间代入离散极小极大原理给出 $\lambda_{k,h}$ 的上界；定理 25.2 给连续特征值的下界，最后移项得到定理。证明还说明不必假设目标特征值简单，这是一个对前 $k$ 个模态的空间估计。

由保形有限元的最佳能量逼近性质，若固定的前 $k$ 个特征函数足够光滑，而且网格与单元满足通常的插值估计，则 $\eta_h$ 能以相应阶数趋向零。在凹角或低正则性下，能量误差的阶数可能下降，不能仍机械套用光滑模态的特征值收敛阶。

## 25.4 频率误差与特征函数误差并非一回事

**命题 25.4（Rayleigh 商误差恒等式与首谱间隙）。** 若 $u$ 为连续问题特征函数、$\|u\|_0=1$、特征值为 $\lambda$，且 $\|v\|_0=1$，则
$$
 \mathcal R(v)-\lambda
 =\|v-u\|_a^2-\lambda\|v-u\|_0^2.
$$
再假设 $\lambda=\lambda_1$ 为简单首特征值，设 $\lambda_2>\lambda_1$。则检验向量的非首模态质量满足
$$
 1-|(v,u_1)_0|^2
 \le\frac{\mathcal R(v)-\lambda_1}{\lambda_2-\lambda_1}.
$$

**证明。** 写 $e=v-u$。特征方程给 $a(u,e)=\lambda(u,e)_0$，归一化给 $2(u,e)_0=-\|e\|_0^2$。展开 $a(v,v)=a(u,u)+2a(u,e)+a(e,e)$ 即得第一个恒等式。对于首特征值，令 $c_j=(v,u_j)_0$，则 $\sum_j|c_j|^2=1$，且
$$
 \mathcal R(v)-\lambda_1
 =\sum_{j\ge2}(\lambda_j-\lambda_1)|c_j|^2
 \ge(\lambda_2-\lambda_1)\sum_{j\ge2}|c_j|^2.
$$
所以得到谱间隙估计。

后面这一结论解释了为什么当首谱间隙很小时，特征值误差看起来很小，却未必意味着振型已经准确地选中。如果首特征值存在重数，应比较与整个首特征空间的距离，再用它与下一不同特征值的间隙，而不是强行匹配一个任意指定的基向量。

进一步阅读：Daniele Boffi, [Finite element approximation of eigenvalue problems](https://www.cambridge.org/core/journals/acta-numerica/article/abs/finite-element-approximation-of-eigenvalue-problems/4BD87CC520C7E11CF402981AA58D77E2), Acta Numerica 19 (2010), 对保形、非保形和混合特征值问题有系统讨论。此处使用能量投影和 Dirichlet 解算子给出了本章需要的保形情形的直接论证。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　用一个帽函数近似首频率。** 区间 $(0,1)$ 内取两端 Dirichlet 条件，只用节点 $0,1/2,1$ 的一维分片线性有限元。求唯一内部帽函数的质量、能量和 Rayleigh 商；与真实首特征值 $\pi^2$ 比较。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　嵌套与维数不可忽略。** 若保形空间 $V_1\subset V_2\subset V$，维数分别为三和五，写出两空间与连续问题的第一个、第三个和第四个特征值之间可以保证的比较关系。为什么不能凭空给 $V_1$ 一个第四特征值？

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　从模态误差到特征值误差。** 假设某问题 $\lambda_1=4$、$\lambda_k=25$，且已验证目标空间能量误差水平 $\eta_h=0.2$。由定理 25.3 给出第 $k$ 个离散特征值的上界与误差上界。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　特征值准，振型就一定准吗？** 设前两个归一化特征函数及特征值为 $(u_1,\lambda_1)$、$(u_2,\lambda_2)$，取 $v=\cos\theta\,u_1+\sin\theta\,u_2$。求其 Rayleigh 商与首模态质量误差，验证命题 25.4 的间隙界取等。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　能量投影确实具有最佳误差。** 对任意 $v_h\in V_h$，证明 $\|u-v_h\|_a^2=\|u-\Pi_hu\|_a^2+\|\Pi_hu-v_h\|_a^2$。若固定前 $k$ 个归一化特征函数各有某个插值 $v_{j,h}\in V_h$ 满足 $\|u_j-v_{j,h}\|_a\le Ch^p$，请给出 $\eta_h$ 的明确上界及相应的特征值收敛阶。

</div>

[本章习题解答](SOLUTIONS.md#第二十五章)
