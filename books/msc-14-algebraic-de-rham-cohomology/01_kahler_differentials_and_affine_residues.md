# 第一章　从万有导子到穿孔直线的留数

从仿射直线上删去 $1$ 和 $-1$，有理函数 $(t^2-1)^{-1}$ 就成为这个开集上的正则函数。于是 $dt/(t^2-1)$ 是一份正则微分形式。它能否写成某个正则函数的微分？这个问题要求原函数也属于同一个局部化环，所以每个极点处的阶数都提供了可以核查的信息。我们先说明导子怎样延伸到分式，再把一份微分形式分拆成各极点的贡献。最后换到无穷远处的坐标，看看这些贡献如何汇合。

## 1.1 导子与局部化

**定义 1.1（Kähler 微分）。** 设 $k$ 是域，$A$ 是交换含幺 $k$-代数，$M$ 是 $A$-模。一个 $k$-导子是满足 $D(ab)=aD(b)+bD(a)$ 的 $k$-线性映射 $D\colon A\to M$。定义 $\Omega^1_{A/k}$ 为由符号 $da$（$a\in A$）生成的 $A$-模，施加关系

$$
d(a+b)=da+db,\qquad d\lambda=0\quad(\lambda\in k),\qquad d(ab)=a\,db+b\,da.
$$

其中 $d\lambda$ 使用 $\lambda$ 在 $A$ 中的像。映射 $d\colon A\to\Omega^1_{A/k}$ 由 $a\mapsto da$ 给出。

**命题 1.2（万有性与局部坐标）。** 每个 $k$-导子 $D\colon A\to M$ 唯一写成 $D=\varphi\circ d$，其中 $\varphi\colon\Omega^1_{A/k}\to M$ 为 $A$-线性映射。特别地，对非零 $Q\in k[t]$ 和 $A=k[t,Q^{-1}]$，有 $\Omega^1_{A/k}=A\,dt$，右侧是秩一自由模，且 $df=f'(t)dt$，其中 $f'\in A$ 是分式导数。

**证明。** 导子满足 $D(1)=0$，因此也消去 $k$ 的像。把生成元 $da$ 送到 $D(a)$ 就保全上述三个关系，定义出 $\varphi$。生成元的像已经给定，所以 $\varphi$ 唯一。

现在取 $A=k[t,Q^{-1}]$。若 $D(t)=m\in M$，用乘法规则归纳得到 $D(a)=a'(t)m$（$a\in k[t]$）。由 $QQ^{-1}=1$ 得 $D(Q^{-1})=-Q^{-2}Q'(t)m$。再归纳可知 $D(f)=f'(t)m$，其中

$$
\left(\frac{a}{Q^n}\right)'=\frac{a'}{Q^n}-\frac{n a Q'}{Q^{n+1}}
\qquad(a\in k[t],\ n\ge 0).
$$

该公式与分式写法无关。若 $a/Q^n=b/Q^m$，则 $aQ^m=bQ^n$，对这个多项式等式逐项求导并除以 $Q^{n+m}$，再代回分式等式，就得到两边相同的分式导数。对两份分式通分相加或直接相乘，公式分别给出加法和乘法规则。因此任意 $m\in M$ 都确定一个导子 $f\mapsto f'm$。特别地，以 $M=A$、$m=1$ 取得把 $dt$ 送到 $1$ 的 $A$-线性映射 $\Omega^1_{A/k}\to A$。以 $M=\Omega^1_{A/k}$、$m=dt$ 可知每个 $df$ 都等于 $f'dt$。这就证明 $dt$ 是一组基。 $\square$

多项式环对应 $Q=1$。倒置 $t-a$ 后，公式给出 $d((t-a)^{-1})=-(t-a)^{-2}dt$。极点次数增加一阶，简单极点项因此值得单独考察。

## 1.2 从复形读出有限极点的留数

**定义 1.3（代数 de Rham 上同调）。** 写 $\Omega^q_{A/k}=\bigwedge_A^q\Omega^1_{A/k}$，其中 $\Omega^0_{A/k}=A$。de Rham 复形 $\Omega^\bullet_{A/k}$ 使用 $k$-线性微分 $d\colon\Omega^q_{A/k}\to\Omega^{q+1}_{A/k}$。在形如 $f_0\,df_1\wedge\cdots\wedge df_q$ 的生成项上，微分取 $df_0\wedge df_1\wedge\cdots\wedge df_q$。对 $k$-概形 $X$，相应的层复形 $\Omega^\bullet_{X/k}$ 在仿射开集上由这些复形给出。其超上同调 $\mathbb H^i(X,\Omega^\bullet_{X/k})$ 记为 $H^i_{\mathrm{dR}}(X/k)$。微分通常只对 $k$ 线性，尽管每一项 $\Omega^q_{X/k}$ 都是准凝聚 $\mathcal O_X$-模。 [Stacks Project，第 10.132 节](https://stacks.math.columbia.edu/tag/0FKF) · [第 50.2 节，层复形](https://stacks.math.columbia.edu/tag/07HX) · [第 50.3 节，上同调定义](https://stacks.math.columbia.edu/tag/0FL6)

**外部输入定理 1.4（仿射计算）。** 对 $X=\operatorname{Spec} A$，有 $H^i_{\mathrm{dR}}(X/k)=H^i(\Omega^\bullet_{A/k})$。这里使用准凝聚层在仿射概形上无高阶上同调，以及逐项无环的有下界复形可取全局截面来求超上同调。一般层复形的构造和这两个上同调工具由所引文献提供。本书在命题 1.2 中直接验证了所用坐标环的微分计算。 [Stacks Project，引理 50.3.1（0FLW）](https://stacks.math.columbia.edu/tag/0FLW)

**命题 1.5（部分分式）。** 任取底域 $k$ 中两两不同的点 $a_1,\ldots,a_r$，允许 $r=0$。置 $Q=\prod_i(t-a_i)$（空积为 $1$）并令 $A=k[t,Q^{-1}]$。每个 $f\in A$ 都有唯一的展开

$$
f=P(t)+\sum_{i=1}^{r}\sum_{j\ge 1} c_{ij}(t-a_i)^{-j},
\qquad P\in k[t],\quad c_{ij}\in k,
$$

其中仅有限多个 $c_{ij}$ 非零。

**证明。** 当 $r=0$ 或 $f$ 没有分母时，取 $P=f$ 就得到所需表达。对于任意分式 $f=F/Q^N$（$N\ge 1$，$r\ge 1$），令 $q_i=(t-a_i)^N$ 和 $B_i=Q^N/q_i$。将 $F$ 除以首一多项式 $Q^N$，得 $F=P Q^N+R$，余式满足 $\deg R<rN$，这里允许 $R=0$。因为 $B_i$ 与 $q_i$ 互素，Bézout 等式给出 $B_i$ 在 $k[t]/(q_i)$ 中的逆。取唯一的次数小于 $N$ 的多项式 $R_i$，使 $R_iB_i\equiv R\pmod{q_i}$。当 $j\ne i$ 时，$q_i$ 整除 $B_j$，所以 $R-\sum_i R_iB_i$ 被每个 $q_i$ 整除。它们两两互素，其积是 $Q^N$，但这个差的次数小于 $rN$，故差为零。除以 $Q^N$，再把 $R_i$ 写成 $t-a_i$ 的多项式，就得到所求展开。反过来，将任意两个候选展开通分到同一个 $Q^N$，对每个 $q_i$ 取余可唯一恢复 $R_i$，随后也唯一恢复 $P$。 $\square$

对 $\omega=f(t)dt$ 定义它在 $a_i$ 的**留数** $\operatorname{Res}_{a_i}\omega=c_{i1}$。这个数亦可从 $u=t-a_i$ 的局部 Laurent 展开读取。分母在 $a_i$ 非零的项在 $k[[u]]$ 中展开，只含非负幂，且 $dt=du$。因此 $du/u$ 的系数就是定义中的 $c_{i1}$。

**定理 1.6（多穿孔直线）。** 沿用命题 1.5 的记号，并设 $k$ 的特征为零。对 $U=\operatorname{Spec} A$，有 $H^0_{\mathrm{dR}}(U/k)=k$ 和 $H^j_{\mathrm{dR}}(U/k)=0$（$j\ge 2$）。在次数一，留数给出同构

$$
H^1_{\mathrm{dR}}(U/k)\longrightarrow k^r,
\qquad [\omega]\longmapsto (\operatorname{Res}_{a_i}\omega)_{i=1}^{r}.
$$

各标准基向量的代表元依次是 $dt/(t-a_i)$。

**证明。** 由命题 1.2 和定理 1.4，只需计算 $A\xrightarrow{d}A\,dt$。对部分分式求导时，多项式部分仍是多项式，$c_{ij}(t-a_i)^{-j}$ 的导数则是 $-j c_{ij}(t-a_i)^{-j-1}$。不同极点或不同阶数的导数项在命题 1.5 的展开中占据不同位置。特征为零保证 $j\ne 0$ 在 $k$ 中可逆，所以导数为零的函数恰是常数。该导数也没有任何简单极点项，于是留数映射在上同调上良定义。

反过来，$t^m dt$（$m\ge 0$）是 $t^{m+1}/(m+1)$ 的微分，$(t-a_i)^{-j}dt$（$j\ge 2$）是 $(t-a_i)^{1-j}/(1-j)$ 的微分。留数全为零的形式是这些项的有限和，因此恰好是全微分。每个 $dt/(t-a_i)$ 的留数向量是第 $i$ 个标准基向量。所以留数同构成立，且其余次数的结果由只有两项的复形读出。 $\square$

**例 1.7。** 在 $k$ 特征为零时，去掉 $1$ 和 $-1$ 得到

$$
\frac{dt}{t^2-1}=\frac12\frac{dt}{t-1}-\frac12\frac{dt}{t+1}.
$$

若把局部原点移到 $1$，令 $u=t-1$，这份形式就是 $du/(u(u+2))$，其 $du/u$ 系数为 $1/2$。在 $-1$ 处同理得 $-1/2$。因此它在这个开集上没有正则原函数。取 $r=0$ 或取唯一穿孔为 $0$，便回到仿射直线和 $\mathbb G_m$ 的基本算例。 [《同调代数》第二十五章，命题 25.3 与例题 25.5](https://github.com/glenzli/math-library/blob/09bdec71f794a165d279f5097168fa8f7709b4d4/books/homological-algebra/25_negative_periodic_cyclic_and_de_rham.md)

## 1.3 把坐标移到无穷远

在射影直线的无穷远点使用坐标 $s=1/t$。命题 1.2 的分式规则给出 $dt=-s^{-2}ds$。任何 $f(t)dt$ 都可在 $s=0$ 展开成 Laurent 级数乘 $ds$，即只有有限个负幂的级数。事实上，在代入 $t=1/s$ 后可把任意非零分母写成 $s$ 的幂乘常数项非零的多项式，后者在 $k[[s]]$ 中有唯一的逆，其系数可按乘积等于 $1$ 逐项求得。记 $ds/s$ 的系数为 $\operatorname{Res}_{\infty}\omega$。

**命题 1.8（无穷远留数）。** 对任意特征的域 $k$，若 $\omega=f(t)dt$ 且 $f\in A$ 如命题 1.5，则

$$
\operatorname{Res}_{\infty}\omega=-\sum_{i=1}^r\operatorname{Res}_{a_i}\omega.
$$

**证明。** 多项式项 $t^m dt$ 在无穷远变为 $-s^{-m-2}ds$，在 $m\ge 0$ 时没有 $ds/s$ 项。对极点项直接换元得到

$$
(t-a_i)^{-j}dt=-s^{j-2}(1-a_i s)^{-j}ds.
$$

右侧的幂级数因子以 $1$ 为常数项。当 $j=1$ 时留数为 $-1$，当 $j\ge 2$ 时系数中没有负幂。将这些结果按部分分式的系数相加即得公式。 $\square$

例 1.7 的两个留数相消，形式在无穷远实际上正则，因为换元后等于 $-ds/(1-s^2)$。在第二章，两张仿射图重叠处会同时看见 $t=0$ 和 $s=0$，留数的这个符号将由图的顺序解释。

## 习题

<div data-mb-exercise="adr-localized-derivation">

**习题 1.1。** 设 $k$ 特征为零，$A=k[t,(t-2)^{-1}]$，$M$ 是 $A$-模。给定 $m\in M$，证明存在唯一的 $k$-导子 $D\colon A\to M$ 满足 $D(t)=m$，再计算 $D((t+1)/(t-2))$。

</div>

<div data-mb-exercise="adr-two-poles-primitive">

**习题 1.2。** 在 $U=\operatorname{Spec}\mathbb Q[t,((t-1)(t+2))^{-1}]$ 上，求下列一形式的两个有限留数，并写出它减去相应的两个简单极点项后的正则原函数。

$$
\omega=\left(\frac{1}{(t-1)^2}+\frac{2t-1}{(t-1)(t+2)}+2t\right)dt.
$$

</div>

<div data-mb-exercise="adr-infinity-sign">

**习题 1.3。** 在 $\mathbb Q(t)$ 上把 $\eta=2dt/(t-1)-3dt/(t+2)$ 改写成 $s=1/t$ 的微分形式，直接读出其无穷远留数，再与有限留数之和比较。求出 $\eta$ 在无穷远的极点阶数。

</div>

<div data-mb-exercise="adr-laurent-power">

**习题 1.4。** 令 $k$ 的特征为零，$m\in\mathbb Z$。由 $u\mapsto t^m$ 定义 $k[u,u^{-1}]\to k[t,t^{-1}]$。求相应的 $H^1_{\mathrm{dR}}$ 拉回，说明 $m=-2$ 和 $m=0$ 时的结果。这里一形式的拉回按 $f(u)du\mapsto f(t^m)d(t^m)$ 计算。

</div>

<div data-mb-exercise="adr-positive-characteristic-laurent">

**习题 1.5。** 设 $k$ 的特征为 $p>0$。逐个 Laurent 幂计算 $H^0_{\mathrm{dR}}(\mathbb G_m/k)$ 和 $H^1_{\mathrm{dR}}(\mathbb G_m/k)$，并说明为何只取 $t=0$ 的留数已无法判断一形式是否为全微分。

</div>
