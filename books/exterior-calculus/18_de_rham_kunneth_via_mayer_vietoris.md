# 第十八章　两个流形做成乘积，闭形式能不能按坐标拆开

在三维环面上，一张闭二形式也许写成三个变系数项，既不像两个因子的乘积，也没有一眼可见的常系数代表。要问的不是它能否逐点拆成几份，而是减去一个恰当形式以后，还有没有必须让两个因子混在一起才写得出的类。本章用有限好覆盖处理这个问题：在可缩小块上先拆开，在重叠处再把连接映射的次数符号对齐，最后还可沿紧纤维积分读出各个分量。

## 18.1 先定义外乘积，而不是猜维数

给光滑流形 $M,N$，令两投影为 $\pi_M,\pi_N$。对 $\alpha\in\Omega^p(M)$、$\beta\in\Omega^q(N)$，写
$$
\alpha\boxtimes\beta=\pi_M^*\alpha\wedge \pi_N^*\beta .
$$
这是先放 $M$ 因子、后放 $N$ 因子的约定。由拉回与外微分交换及分次 Leibniz 公式，
$$
d(\alpha\boxtimes\beta)=d\alpha\boxtimes\beta+(-1)^p\alpha\boxtimes d\beta .
$$
因此两个闭代表给一个闭代表；若一边换成相差恰当项的闭代表，它们的外乘积相差恰当项，得到总次数 $r$ 的自然映射
$$
K^r:\bigoplus_{p+q=r}H_{\rm dR}^p(M)\otimes_\mathbb R H_{\rm dR}^q(N)
\longrightarrow H_{\rm dR}^r(M\times N).
$$
其中张量积是代数张量积，每个元素是有限和，不默认允许无穷线性组合。

乘法也可以逐项检验。若类 $a,b,a',b'$ 的次数分别为 $p,q,p',q'$，则
$$
K(a\otimes b)\,K(a'\otimes b')
=(-1)^{qp'}K\bigl((a a')\otimes(b b')\bigr).
$$
符号来自把 $N$ 的 $q$ 次形式跨过第二个 $M$ 形式的 $p'$ 个微分。换句话说，源空间应赋予分次张量积乘法，不是两边毫不相干地分别相乘。

## 18.2 Mayer–Vietoris 连接箭头怎样通过外乘积

**定理 18.1（有限好覆盖下的普通 de Rham Künneth）。** 若 $N$ 有有限好覆盖，即每个非空有限交集光滑可缩，则 $K^r$ 对所有 $r$ 都是同构。对 $M$ 不需要有限好覆盖假设。

**证明。** 把 $N$ 写为两个开集 $U,V$ 的并，令 $W=U\cap V$，用第九章的相减方向 $b_U|_W-b_V|_W$ 定义普通 Mayer–Vietoris 连接映射 $\delta$。取闭形式 $\alpha\in\Omega^p(M)$，另取 $W$ 上的闭形式 $\beta$。先让 $b_U,b_V$ 是 $\beta$ 的一对提升，即 $b_U|_W-b_V|_W=\beta$。则 $db_U,db_V$ 拼成代表 $\delta[\beta]$ 的形式。对积覆盖 $M\times U,M\times V$，可选 $\alpha\boxtimes b_U,\alpha\boxtimes b_V$ 为 $\alpha\boxtimes\beta$ 的提升。在求外微分时必须跨过左侧的 $\alpha$，所以
$$
\delta_{\rm prod}([\alpha]\boxtimes[\beta])
=(-1)^p[\alpha]\boxtimes\delta[\beta].
$$
因此，在将 $H^p(M)$ 张量到 $N$ 的 Mayer–Vietoris 序列时，只须把相应的连接箭头乘 $(-1)^p$，外乘积就与所有箭头交换。这个改号不改变正合性：除连接箭头外，限制与相减显然交换。对固定的总次数，实向量空间张量保持正合，取有限直和也保持正合。

现在按好覆盖的块数归纳。空集的群全为零；若 $N$ 非空且可缩，投影 $M\times N\to M$ 是光滑同伦等价，抽象上 $H(N)$ 只有零次常函数，外乘积正是投影拉回，结论成立。至少两块时，把前面各块的并记 $U$，最后一块记 $V$。$W$ 由 $V$ 与前面各块的交集覆盖，这也是块数更少的好覆盖（删去空块）。于是 $U,V,W$ 的每一项都已满足结论。比较两套五项正合序列：左边为张量后的 $N$ 覆盖序列，右边为 $M\times N$ 的覆盖序列；中间项比较 $K^r$，两侧四个比较箭头已是同构。五引理给中间亦为同构。由前一节的乘法核对，这也是分次代数同构。

有限条件不能无声删掉。令 $M=N=\mathbb N$，视为零维离散流形。普通零次上同调是所有实值函数，所以积空间的零次类可看成任意实矩阵 $(f(i,j))$。外乘积的像是有限和 $\sum_{\ell}a_\ell(i)b_\ell(j)$，这样的矩阵行空间有限维。矩阵 $f(i,j)=\mathbf 1_{i=j}$ 的行线性独立，故不是外乘积有限和。在本例中，障碍首先出现在次数零，并不需要高阶上同调。

## 18.3 沿紧纤维积分，把系数读出来

现在令 $N$ 为紧定向无边界 $n$ 维流形，取 $H^q(N)$ 的一组闭代表 $\beta_{q,i}$。由第十三章的积分对偶，每组可取一组互补次数的闭代表 $\widehat\beta_{q,j}$，使
$$
\int_N\beta_{q,i}\wedge\widehat\beta_{q,j}=\mathbf1_{i=j}.
$$
第十三章给出紧流形有有限球型好覆盖，所以定理适用。对 $M\times N$ 上的闭 $r$ 形式 $\omega$，定义
$$
c_{q,j}=\left[(\pi_M)_!\left(\omega\wedge\pi_N^*\widehat\beta_{q,j}\right)\right]
\in H^{r-q}_{\rm dR}(M).
$$
因 $N$ 紧，任何普通形式在此投影下都具备第十四章的竖向紧支集条件；又因纤维无边界，积分与 $d$ 交换。故公式能在上同调类上定义。在一项 $\alpha\boxtimes\beta_{q',i}$ 上，若 $q'\ne q$，配对所需的纤维次数不对，该项不贡献；若 $q'=q$，按底面在前的积分约定恰给 $\mathbf1_{i=j}[\alpha]$，没有附加符号。由此 $c_{q,j}$ 正是 $[\omega]$ 在 $\beta_{q,j}$ 方向上的系数。

**例 18.2（高维环面的所有普通类）。** 每个单位圆的普通上同调由常数 $1$ 和一形式 $d\theta$ 组成。迭代定理得
$$
H_{\rm dR}^\bullet(T^n)=\bigwedge_{\mathbb R}([d\theta_1],\ldots,[d\theta_n]) .
$$
总次数 $r$ 的基由所有递增的 $r$ 个指标给出。真正让这些代表不混淆的不是坐标选择巧妙，而是乘积同构加上交错乘法。关于这一有限好覆盖证法，可对读 [Bott 与 Tu，Differential Forms in Algebraic Topology](https://link.springer.com/book/10.1007/978-1-4757-3951-0) 的乘积公式部分。

## 18.4 习题

<div data-mb-exercise="ch18-ex01">

在 $S^1\times S^1$ 取两单位周期角 $x,y$，令 $a=[dx]$、$b=[dy]$ 分别属于两个因子。求 $(1\otimes b)(a\otimes1)$，并用底面在前的取向核对其积分。

</div>

<div data-mb-exercise="ch18-ex02">

计算 $S^2\times S^3$ 的普通 de Rham 上同调环，写出生成元的次数、非零乘积，并给出顶次乘积积分为一的代表。

</div>

<div data-mb-exercise="ch18-ex03">

把 $T^3$ 写成 $S^1_x\times T^2_{y,z}$，令 $\omega=dx\wedge dy+dy\wedge dz+2\,dz\wedge dx+d(f\,dx)$，其中 $f$ 任意光滑周期函数。对纤维一次基 $[dy],[dz]$，选一组互补积分对偶，按正文公式读出两项系数。

</div>

<div data-mb-exercise="ch18-ex04">

在单位 $n$ 维环面，设 $1\le i_1<\cdots<i_r\le n$，将未出现的坐标固定为零，对所得的 $r$ 维坐标环面按 $\theta_{i_1},\ldots,\theta_{i_r}$ 的顺序取向。证明沿它积分闭 $r$ 形式时，只读出外积基中对应这个指标组的系数。

</div>

<div data-mb-exercise="ch18-ex05">

在离散 $\mathbb N\times\mathbb N$ 上，设 $f(i,j)=1$ 当且仅当 $i\le j$，否则为零。证明这个普通零次类也无法写成有限个两因子外乘积的和。可用任意大小的首段方阵检验。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
