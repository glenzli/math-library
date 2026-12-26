# 第一百六十八章　无限矩阵乘积态的表示、条件期望与因子性

有限维矩阵代数上的每一个忠实状态都由一个严格正密度矩阵给出。当我们无限次张量这些带状态的矩阵代数时，所选密度矩阵会成为无限表示的一部分；这种构造并不等同于先建立无穷代数再任意选择状态。为了理解非迹状态下的 von Neumann 因子，本章构造带指定参考向量的 Hilbert 空间不完全张量积，用局部左、右作用证明乘积向量循环且分离。随后建立有限头部条件期望、强星逼近和中心消失，为下一章计算无穷乘积态的模算子与迹障碍奠定具体表示基础。

## 168.1　有限矩阵的带态表示与参考向量

对每个整数 $j\ge1$，取 $d_j\ge1$、$A_j=M_{d_j}(\mathbb C)$，取严格正的矩阵 $D_j$ 且 $\operatorname{tr}(D_j)=1$，其中 $\operatorname{tr}$ 是普通未归一矩阵迹。定义忠实状态
$$
\varphi_j(a)=\operatorname{tr}(D_j a).
$$
令 $K_j=A_j$ 配以 Hilbert–Schmidt 内积 $\langle x,y\rangle=\operatorname{tr}(x^*y)$，第二变量线性，参考单位向量 $\Omega_j=D_j^{1/2}$。在 $K_j$ 上分别取局部左、右乘法
$$
L_j(a)x=ax,\qquad R_j(b)x=xb.
$$
因 $\operatorname{tr}(D_j)=1$，$\|\Omega_j\|=1$。向量态 $\langle\Omega_j,L_j(a)\Omega_j\rangle$ 正是 $\varphi_j(a)$；严格正性使 $\Omega_j$ 作为矩阵可逆，故左乘族与右乘族各自作用于 $\Omega_j$ 都能张成整个 $K_j$。

构造 Hilbert 空间
$$
K=\bigotimes_{j\ge1}(K_j,\Omega_j)
$$
的含义是：先对每个 $n$ 取有限张量 $K_1\otimes\cdots\otimes K_n$，用等距映射 $\xi\mapsto \xi\otimes\Omega_{n+1}$ 嵌入下一层，再对所得递增等距直极限取 Hilbert 完备化。因此有限激发张量
$$
\xi_1\otimes\cdots\otimes\xi_n\otimes\Omega_{n+1}\otimes\cdots
$$
的线性张成稠密。所有局部算子均在有限多个位置作用、在其他位置为单位，故在该完备化上有同样的范数界。记全参考向量为 $\Omega=\Omega_1\otimes\Omega_2\otimes\cdots$，记局部左乘生成的 von Neumann 代数为
$$
M=W^*(L_j(A_j):j\ge1),\qquad
\varphi(x)=\langle\Omega,x\Omega\rangle.
$$
对有限张量 $a_1\otimes\cdots\otimes a_n$，其左乘表示下的向量态为 $\prod_{j=1}^n\varphi_j(a_j)$。

**命题 168.1（忠实正规的乘积态）。** $\Omega$ 对 $M$ 循环且分离，$\varphi$ 为忠实正规归一状态。

**证明。** 每个 $K_j$ 中任意向量都可写作 $a_j\Omega_j$，故有限激发张量是局部左乘代数作用于 $\Omega$ 的向量，线性张成稠密，因此 $\Omega$ 循环。同样每个局部向量也可写作 $\Omega_j b_j$，所以局部右乘代数作用于 $\Omega$ 的向量稠密。

各位置的左、右乘彼此交换，因而所有局部右乘属于 $M'$。若 $x\in M$ 且 $x\Omega=0$，则对每个局部右乘算子 $R$，有 $xR\Omega=Rx\Omega=0$；这些向量稠密，故 $x=0$。这证明分离性。向量态在具体 von Neumann 代数上正规，归一由单位参考向量得到；若 $x\ge0$ 且 $\varphi(x)=0$，则 $\|x^{1/2}\Omega\|=0$，分离性给 $x=0$，故忠实。证毕。

这里不同的忠实参考态可能产生不等价的无穷表示。即使每个局部代数都是同一种全矩阵，亦不能简单把所有选择都识别成迹乘积的那一个表示。

## 168.2　有限头与尾部条件期望

记 $M_n=W^*(L_j(A_j):1\le j\le n)$。它是全矩阵代数 $A_1\otimes\cdots\otimes A_n$ 的左乘表示，是有限因子。Hilbert 空间可自然拆分为
$$
K=K_{\le n}\otimes K_{>n},\quad
K_{\le n}=K_1\otimes\cdots\otimes K_n,\quad
K_{>n}=\bigotimes_{j>n}(K_j,\Omega_j),
$$
并且 $M=M_n\bar\otimes M_{>n}$，其中 $M_{>n}$ 是在尾部空间上的局部左乘 von Neumann 闭包。这是因为有限头与尾部的局部左作用正是两个张量因子上的生成元，取 von Neumann 闭包得到空间张量积。

记尾部参考向量状态为 $\varphi_{>n}$。在该分解中定义有限头条件期望
$$
E_n=\operatorname{id}_{M_n}\bar\otimes\varphi_{>n}:M\to M_n
$$
（把输出自然识别为 $M_n\otimes1$）。

**命题 168.2（头部条件期望）。** $E_n$ 是保 $\varphi$ 的忠实正规含幺完全正条件期望，并且在向量表示上满足
$$
E_n(x)\Omega=Q_n(x\Omega)\quad(x\in M),
\tag{168.1}
$$
其中 $Q_n$ 是到 $K_{\le n}\otimes\mathbb C\Omega_{>n}$ 的正交投影。

**证明。** 因头部代数有限维，任意 $x\in M_n\bar\otimes M_{>n}$ 可按头矩阵单位写成有限系数矩阵，系数在尾部代数中。对每个系数取正规状态 $\varphi_{>n}$ 得正规线性映射；它含幺且完全正（将任意正矩阵的任意标量向量合同变换后由尾部状态的正性得到输出的矩阵正性）。它固定头代数、具有头双模性，而且保乘积态，所以是保态条件期望。若 $x\ge0,E_n(x)=0$，则 $\varphi(x)=\varphi(E_n(x))=0$，由命题 168.1 忠实性得 $x=0$，故期望忠实。

对任意 $a\in M_n$，
$$
\langle a\Omega,E_n(x)\Omega\rangle
=\varphi(a^* E_n(x))
=\varphi(E_n(a^*x))=\varphi(a^*x)
=\langle a\Omega,x\Omega\rangle.
$$
而 $E_n(x)\Omega$ 属于 $K_{\le n}\otimes\mathbb C\Omega_{>n}$，且 $M_n\Omega$ 恰张成这有限维空间。因此得到正交投影恒等式 (168.1)。证毕。

**推论 168.3（有限头的双侧强逼近）。** 对所有 $x\in M$，
$$
E_n(x)\longrightarrow x\quad\text{强星收敛},
\qquad \|E_n(x)\|\le\|x\|.
\tag{168.2}
$$

**证明。** 含幺完全正映射是范数收缩，故有统一范数界。因有限激发向量稠密且 $Q_n$ 的像递增，$Q_n\to I$ 强收敛，所以 (168.1) 表明 $E_n(x)\Omega\to x\Omega$。对任意局部右乘算子 $R$，它与 $M$ 交换，故
$$
(E_n(x)-x)R\Omega=R(E_n(x)-x)\Omega\to0.
$$
局部右乘向量稠密，统一范数界将收敛推广到整个 Hilbert 空间，所以 $E_n(x)\to x$ 强收敛。对 $x^*$ 同样适用，且条件期望保伴随，因此 $E_n(x)^*\to x^*$ 强收敛。证毕。

## 168.3　中心消失

**定理 168.4（无穷乘积表示的因子性）。** 上述无穷带态矩阵乘积生成的 $M$ 是 von Neumann 因子。

**证明。** 若 $z\in Z(M)$，则对 $a\in M_n$ 有 $az=za$。由双模性，$aE_n(z)=E_n(z)a$，而 $E_n(z)$ 属于全矩阵因子 $M_n$，所以 $E_n(z)$ 为某个标量乘单位。乘积态被保持，故该标量恰为 $\varphi(z)$，与 $n$ 无关。由 (168.2) 的强收敛得 $z=\varphi(z)1$。因此中心只含标量。证毕。

同时 $M$ 为递增有限维代数 $M_n$ 的强闭包（事实上已有保态期望的直接逼近）。因此它具有超有限即 hyperfinite 的结构：由有限维子代数递增强生成。这一定义描述代数逼近结构，并不自动判定因子是 I、II 还是 III 型。

若每个 $D_j=d_j^{-1}I$，乘积态在局部代数上为迹，再用 (168.2) 的有界强逼近及向量态连续性推广到所有 $M$，所以 $M$ 带忠实正规归一迹。若再有无穷多个 $d_j>1$，则局部矩阵维数无界，因而 $M$ 不能是有限维因子；结合有限因子分类，它为 II$_1$ 型并恢复迹矩阵乘积的超有限因子构造。对于一般 $D_j$，则不能沿用这条证明推出 $\varphi$ 为迹或 $M$ 为有限因子。

## 168.4　一个局部矩阵读数

若每个局部均为 $M_2$，且 $D_j=\operatorname{diag}(p_j,1-p_j)$、$0<p_j<1$，取第 $j$ 位置的对角投影 $P_j=L_j(E_{11})$。这些投影彼此交换，乘积态满足
$$
\varphi(P_{i_1}\cdots P_{i_k})=p_{i_1}\cdots p_{i_k}
$$
当指标互异时成立；若有重复指标，利用投影幂等先约去重复即可。因此这些对角投影呈现经典独立 Bernoulli 试验结构，虽然整个代数非交换。下一章将以恒定 $p_j=p$ 的情形利用这一事实排除正常归一迹，并与模谱的直接计算作比较。

## 习题

[查看本章题解](SOLUTIONS.md#第一百六十八章)

<div data-mb-exercise="ch168-ex01">

**练习 168.1（带态局部表示）。** 对 $D=\operatorname{diag}(p,1-p)$、$p\in(0,1)$，在 Hilbert–Schmidt 空间中令 $\Omega=D^{1/2}$。分别找出将 $\Omega$ 左乘与右乘变成 $E_{12}$ 的具体矩阵。

</div>

<div data-mb-exercise="ch168-ex02">

**练习 168.2（头期望的具体值）。** 在恒定二阶密度 $D=\operatorname{diag}(p,1-p)$ 的无穷乘积中，计算
$$
E_1(L_1(E_{12})L_2(E_{11})L_3(E_{22})),\quad
E_2(L_1(E_{12})L_2(E_{11})L_3(E_{22})).
$$

</div>

<div data-mb-exercise="ch168-ex03">

**练习 168.3（不正参考矩阵的失败）。** 若局部矩阵 $D$ 为半正但不可逆，说明为什么参考向量未必对整个左乘矩阵代数分离，并给出一个具体非零左乘矩阵湮灭参考向量的例子。

</div>

<div data-mb-exercise="ch168-ex04">

**练习 168.4（嵌套头期望）。** 对 $m\le n$，证明 $E_mE_n=E_m=E_nE_m$，并用正交投影恒等式说明 $\|(E_n(x)-x)\Omega\|$ 随 $n$ 递减。

</div>

<div data-mb-exercise="ch168-ex05">

**练习 168.5（局部数算子）。** 设恒定 $D=\operatorname{diag}(p,1-p)$，令 $N_n=\sum_{j=1}^n P_j$，其中 $P_j$ 为前述对角投影。求乘积态下 $N_n$ 的矩生成函数 $\varphi(e^{uN_n})$（$u\in\mathbb R$）、均值、方差。

</div>
