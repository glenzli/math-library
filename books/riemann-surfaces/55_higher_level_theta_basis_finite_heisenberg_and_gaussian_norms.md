# 第五十五章　把 Theta 线丛取 k 次幂后，为什么恰有 k 的亏格次方个全纯截面

上一章构造了复环面上的主极化 Theta 线丛。本章在不直接调用 Abel 簇 Riemann–Roch 的前提下，利用准周期 Fourier 系数关系完全求出每个正次幂上的全纯截面。进一步，环面上的分数周期平移会在这个空间中呈现一个有限 Heisenberg 对易关系，并使不同 Theta 基截面具有完全相同的精确范数。

## 55.1 第 k 层截面的 Fourier 递推

沿用 $\Omega=\Omega^T$ 且 $Y=\operatorname{Im}\Omega>0$ 的假设，$\Lambda=\mathbb Z^g+\Omega\mathbb Z^g$，$A_\Omega=\mathbb C^g/\Lambda$。令 $k\ge1$ 为整数，写 $L^k$ 为上一章 Theta 线丛的 $k$ 次张量幂。

其全纯截面由满足

$$
 f(z+m)=f(z),\qquad
 f(z+\Omega l)=e^{-\pi ik l^T\Omega l-2\pi ik l^Tz}f(z)
 \tag{55.1}
$$

的整函数 $f$ 给出。由第一式，$f$ 可视为 $(\mathbb C^*)^g$ 上关于坐标 $e^{2\pi iz_j}$ 的全纯函数，故有在紧多圆环域内正常收敛的 Laurent 展开，等价地可写成

$$
 f(z)=\sum_{n\in\mathbb Z^g}c_n e^{2\pi in^Tz}.
 \tag{55.2}
$$

这里 Laurent 系数可由多圆周 Cauchy 积分逐个提取，唯一性及正常收敛是标准多变量 Laurent 理论（也可逐坐标用一维 Cauchy 公式得到）。

把 (55.2) 代入第二准周期式并比较指数 $e^{2\pi in^Tz}$ 的系数，

$$
 \boxed{c_{n+kl}=\exp(\pi ik l^T\Omega l+2\pi in^T\Omega l)c_n.}
 \tag{55.3}
$$

因此每个模 $k\mathbb Z^g$ 的剩余类只需要一个初始 Fourier 系数。特别地，截面空间的维数至多为 $k^g$。

## 55.2 每个剩余类给一个基截面

取 $a$ 遍历 $(\mathbb Z/k\mathbb Z)^g$ 的代表（例如每个坐标为 $0,\ldots,k-1$），定义

$$
 \theta_{a,k}(z\mid\Omega)=
 \sum_{n\in\mathbb Z^g}
 \exp\left(
     \pi ik(n+a/k)^T\Omega(n+a/k)
     +2\pi ik(n+a/k)^Tz
 \right).
 \tag{55.4}
$$

和上一章相同的正定 Gaussian 上界适用，因为 $n+a/k$ 只改变固定平移，所以该级数在紧集正常收敛并全纯。若改代表 $a\mapsto a+km$，只需重标 $n$，函数不变。第一周期关系由所有 Fourier 频率 $kn+a$ 为整数得到；第二周期关系通过重标 $n\mapsto n+l$ 得到 (55.1)。不同的 $a$ 拥有互不相交的 Fourier 频率剩余类，且对每个 $a$，其初始频率的系数 $e^{\pi i a^T\Omega a/k}\ne0$。

**定理 55.1。** 函数 $\theta_{a,k}$ 构成 $H^0(A_\Omega,L^k)$ 的一组基，特别地

$$
 \boxed{\dim H^0(A_\Omega,L^k)=k^g.}
 \tag{55.5}
$$

**证明。** 由互不相交的 Fourier 支撑与非零初始系数，所有 $\theta_{a,k}$ 线性无关；数量为 $k^g$。上一节递推已经证明任何全纯截面的全部系数由 $k^g$ 个剩余类的初始项确定。因此维数上界和下界相同，这些截面就是一组基。证毕。

当 $k=1$，只有一个剩余类，得到 $\dim H^0(A_\Omega,L)=1$；唯一的生成元（差常数因子）即本书上一章的 $\theta$。本章计算与高维上 $L$ 为主极化、$c_1(L)^g=g!$ 的结果相容，却不以高维 Riemann–Roch 为证明输入。

## 55.3 k 分点的两个平移算子

令 $e_j$ 是第 $j$ 个标准基向量。在整函数表达中定义

$$
 \begin{aligned}
 T_j f(z)&=f(z+e_j/k),\\
 S_j f(z)&=e^{\pi i\Omega_{jj}/k+2\pi iz_j}\,
                 f(z+\Omega e_j/k).
 \end{aligned}
 \tag{55.6}
$$

为什么第二个平移要乘一个全纯因子？由于 $L^k$ 的准周期性含 $z$，直接把 $z$ 改成 $z+\Omega e_j/k$ 会改变它的变换规律。这里的因子恰抵消多余指数；也可通过下面基截面上的作用验证两个算子均保留截面空间。

对 (55.4)，第一个平移的 Fourier 因子是 $e^{2\pi i(kn_j+a_j)/k}=e^{2\pi i a_j/k}$。第二个平移加因子，在二次指数中恰合成为 $n+a/k+e_j/k$，在线性指数亦相同。因此

$$
 \boxed{T_j\theta_{a,k}=\zeta^{a_j}\theta_{a,k},\qquad
 S_j\theta_{a,k}=\theta_{a+e_j,k},\qquad \zeta=e^{2\pi i/k}.}
 \tag{55.7}
$$

第二式对 $a$ 模 $k$ 理解。由此立即得到

$$
 T_iS_j=\zeta^{\delta_{ij}}S_jT_i,\qquad
 T_i^k=S_i^k=I,\qquad T_iT_j=T_jT_i,\quad S_iS_j=S_jS_i.
 \tag{55.8}
$$

事实上第一式直接在基上验证：先 $S_j$ 再 $T_i$ 使指标第 $i$ 位增量 $\delta_{ij}$。这是有限 Heisenberg 型的对易关系；虽然基底上的环面平移可交换，线丛作用的提升却相差一个中心相位。这反映了正整数交替型 (54.7) 的存在。

## 55.4 不可约性及基的唯一性信息

考虑 $H^0(A_\Omega,L^k)$ 的一个非零复子空间 $W$，假设它在全部 $T_i,S_j$ 下不变。取非零 $f\in W$ 写成 $\sum_a d_a\theta_{a,k}$，至少某个 $d_a\ne0$。定义

$$
 P_a=\frac1{k^g}\sum_{b\in(\mathbb Z/k\mathbb Z)^g}
     \zeta^{-a\cdot b}T_1^{b_1}\cdots T_g^{b_g}.
 \tag{55.9}
$$

由有限根单位的正交关系，作用到 $\theta_{c,k}$ 时所得乘子是 $k^{-g}\sum_b\zeta^{(c-a)\cdot b}$，当 $c=a$ 时为一，否则为零。于是 $P_af=d_a\theta_{a,k}$ 属于 $W$。再应用 $S_i$ 逐步移动指标，可以得到每个 $\theta_{c,k}$，所以 $W$ 已是整个空间。

这证明上述表示不可约，而 (55.9) 明确给出了用可交换的 $T$ 系统选择每个一维特征方向的投影。有限 Heisenberg 关系不只是形式上的群记号：它把 Theta 基分成频率角色并通过另一组平移将它们连通。

## 55.5 Hermitian 范数下的精确正交归一

用上一章 Hermitian 度量的 $k$ 次幂和环面格坐标上归一化的 Haar 测度定义内积

$$
 \langle f,h\rangle_k=
   \int_{[0,1]^{2g}} f(u+\Omega v)\overline{h(u+\Omega v)}
             e^{-2\pi k v^TYv}\,du\,dv.
 \tag{55.10}
$$

由 (54.4)，被积函数对 $u,v$ 的格平移不变，因此这确是截面内积。先对 $u$ 积分：不同格频率 $kn+a$ 的 Fourier 指数正交。所以 $a\ne a'$ 时 $\langle\theta_{a,k},\theta_{a',k}\rangle_k=0$。当 $a=a'$，正交性只留下相同 $n$，每项被积函数的模平方与度量因子相乘后为

$$
 e^{-2\pi k(n+a/k)^TY(n+a/k)}
 e^{-4\pi k(n+a/k)^TYv}
 e^{-2\pi k v^TYv}
 =e^{-2\pi k(n+a/k+v)^TY(n+a/k+v)}.
$$

把 $v$ 积分的单位立方体按 $n+a/k$ 平移后，其内部不重叠且铺满 $\mathbb R^g$（忽略边界）。逐项积分合法（正常收敛，且对角和非负），故

$$
 \boxed{\langle\theta_{a,k},\theta_{a',k}\rangle_k
  =\delta_{aa'}\int_{\mathbb R^g}e^{-2\pi k w^TYw}\,dw
  =\frac{\delta_{aa'}}{\sqrt{\det(2kY)}}.}
 \tag{55.11}
$$

最后一式由正定实矩阵正交对角化以及一维 Gaussian 积分 $\int_{\mathbb R}e^{-\pi b x^2}dx=b^{-1/2}$ 得出。因此所有基截面范数相等，乘以 $(\det(2kY))^{1/4}$ 即得正交归一基；(55.7) 也随即证明 $T_i,S_i$ 在该内积下是酉算子。这里的规范完全指定了测度和纤维度量，改变任何一个常数因子都可能改变数值范数，但不改变正交性与空间维数。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 对 $g=1,k=3$，由 (55.3) 说明任意截面的 Fourier 系数如何从 $c_0,c_1,c_2$ 决定；写出 $c_4$ 与 $c_1$ 的关系。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 对 $g=1,k=2$，以有序基 $(\theta_{0,2},\theta_{1,2})$ 写出 $T_1,S_1$ 的矩阵，并核验二者反对易。

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 对 $g=2,k=3$，写出 $P_{(1,2)}$ 作用于任意基截面 $\theta_{a,3}$ 的求和式，说明为何它是秩一投影。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 当 $g=2,\ Y=\operatorname{diag}(1,4),\ k=2$ 时，计算截面空间维数、每个基截面的平方范数及所需的正交归一因子。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 用 $T_i$ 的特征方向投影和 $S_j$ 的平移，证明任何与所有 $T_i,S_j$ 交换的线性算子必须为标量乘法。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
