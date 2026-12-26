# 第三十二章　矩阵相对熵的奇异边界与一般有限 Kraus 映射下的单调性

上一章在严格正定矩阵上证明相对熵的联合凸性和偏迹单调性，并用熵连续性将强次可加性延拓到半正定态。但是，相对熵本身在奇异参考矩阵处不一定有限。因此如果希望从偏迹推进到更一般的有限矩阵映射，甚至讨论纯态等秩亏情形，必须先精确处理参考矩阵的支撑。本章证明合适的广义相对熵极限，再由等距嵌入与偏迹的复合给一般有限 Kraus 映射的单调性，最后导出一个比较相对熵与迹距离的经典尖锐不等式。

## 32.1　广义相对熵的支撑条件

设同一 $n$ 维空间上的自伴半正定矩阵 $A,B$。定义 $\operatorname{supp}A=(\ker A)^\perp$。对谱函数中的 $a\log a$ 取连续约定 $0\log0=0$。若 $\operatorname{supp}A\subseteq\operatorname{supp}B$，在 $\operatorname{supp}B$ 上的 $\log B$ 定义良好，可在 $\ker B$ 上延拓为零，令
$$
 D(A\Vert B)=\operatorname{tr}(A\log A)-\operatorname{tr}(A\log B).
$$
若 $\operatorname{supp}A\not\subseteq\operatorname{supp}B$，则定义 $D(A\Vert B)=+\infty$。特别 $A=0$ 时 $D(0\Vert B)=0$。这里不要求 $A,B$ 迹为一；不归一化时相对熵的有限值可能为负（见上一章习题）。

**定理 32.1（同时正定化的精确极限）。** 在扩展实数意义下，
$$
 \lim_{\varepsilon\downarrow0}
 D(A+\varepsilon I\Vert B+\varepsilon I)=D(A\Vert B).
 \tag{32.1}
$$

**证明。** 由 $x\log x$ 的零端连续性并在 $A$ 的本征基中计算，有
$$
 \operatorname{tr}[(A+\varepsilon I)\log(A+\varepsilon I)]
           \longrightarrow \operatorname{tr}(A\log A).
$$
取 $B$ 的正交本征基 $v_j$，本征值 $b_j\ge0$，记 $a_j=\langle v_j,Av_j\rangle\ge0$。则
$$
 \operatorname{tr}[(A+\varepsilon I)\log(B+\varepsilon I)]
           =\sum_j(a_j+\varepsilon)\log(b_j+\varepsilon).
$$
当 $b_j>0$ 对应项趋于 $a_j\log b_j$。当 $b_j=0$，若 $a_j=0$，该项为 $\varepsilon\log\varepsilon\to0$；若 $a_j>0$，该项趋于 $-\infty$，没有其它项可以产生相反方向的无穷抵消，因为其余项各有有限极限或同向发散。

又 $a_j=0$ 等价于 $\|A^{1/2}v_j\|^2=0$，即 $Av_j=0$。因此全部 $b_j=0$ 的对角项同时有 $a_j=0$，恰等价于 $\ker B\subseteq\ker A$，也就是 $\operatorname{supp}A\subseteq\operatorname{supp}B$。有限情形的极限恰为上述谱支撑定义；否则第二个迹趋 $-\infty$ 而第一个迹有有限极限，故差趋 $+\infty$。证毕。

这一定理不能被简化成“相对熵是半正定矩阵上的普通连续函数”。不同奇异路径的连续性要另行分析；这里只用经过证明的同加 $\varepsilon I$ 极限。

## 32.2　联合凸性、偏迹和等距嵌入

**推论 32.2（半正定输入的联合凸性与偏迹单调性）。** 对有限组同维半正定矩阵 $A_i,B_i$、正权重 $w_i$ 满足 $\sum_iw_i=1$，有
$$
 D\!\left(\sum_i w_iA_i\Big\Vert\sum_iw_iB_i\right)
               \le\sum_iw_iD(A_i\Vert B_i).
 \tag{32.2}
$$
对任意有限张量空间 $\mathcal H\otimes\mathcal K$ 上的半正定 $A,B$，有
$$
 D(\operatorname{tr}_{\mathcal K}A\Vert\operatorname{tr}_{\mathcal K}B)
 \le D(A\Vert B).
 \tag{32.3}
$$

**证明。** 若 (32.2) 右侧某项为 $+\infty$，不等式自动成立。否则对每一对同时加 $\varepsilon I$，应用上一章定理31.2。因权重和为一，平均后的两矩阵各加的是同一个 $\varepsilon I$。由 (32.1) 逐项取极限即得 (32.2)（右端有限也保证左端不可能趋正无穷）。权重为零的项可直接省去。

对于 (32.3)，若右侧无穷无需证明，若有限则对 $A+\varepsilon I,B+\varepsilon I$ 使用正定输入的定理31.4。令 $k=\dim\mathcal K$，偏迹后的附加项均为 $k\varepsilon I_{\mathcal H}$。由 (32.1) 对两边取极限（左边只是采用 $k\varepsilon$ 作为趋零参数），便得 (32.3)。证毕。

还可直接检查支撑保持：若 $\operatorname{supp}A\subseteq\operatorname{supp}B$，存在有限 $C\ge0$ 使 $A\preceq CB$（在 $\operatorname{supp}B$ 上 $B$ 的最小特征值严格正；若支撑为空则 $A=B=0$）。任何正线性映射 $\Psi$ 都保持该矩阵序，所以 $\Psi(A)\preceq C\Psi(B)$；因此 $\ker\Psi(B)\subseteq\ker\Psi(A)$。这独立解释了有限输入相对熵不应经过同一个正映射变成支撑不相容的输出。

**引理 32.3（等距嵌入下的不变性）。** 若 $V:\mathbb C^n\to\mathbb C^m$ 是等距嵌入，即 $V^*V=I_n$，则
$$
 D(VAV^*\Vert VBV^*)=D(A\Vert B).
 \tag{32.4}
$$

**证明。** 在目标空间中将 $\operatorname{im}V$ 的一组正交基补为完整正交基。相对于这组基，$VAV^*$ 与 $VBV^*$ 分别是 $A\oplus0$、$B\oplus0$ 的酉表示。其支撑相容性等价于原支撑相容性。在有限情形，零块对两个迹均无贡献，酉基变换保持迹，故 (32.4) 成立；在无穷情形两侧均为 $+\infty$，也成立。证毕。

## 32.3　有限 Kraus 映射的精确变分表示

考虑有限矩阵映射
$$
 \Psi(X)=\sum_{j=1}^r K_jXK_j^*,\qquad
 K_j:\mathbb C^n\to\mathbb C^m,\qquad
 \sum_jK_j^*K_j=I_n .
 \tag{32.5}
$$
它保持半正定性，并由迹的循环性保持迹。将其称为有限 Kraus 保迹映射。定义线性嵌入
$$
 Vx=\sum_j K_jx\otimes e_j\in\mathbb C^m\otimes\mathbb C^r.
$$
因 $\|Vx\|^2=\sum_j\|K_jx\|^2=\|x\|^2$，$V$ 是等距。又展开
$VXV^*=\sum_{j,\ell}K_jXK_\ell^*\otimes e_je_\ell^*$，对第二因子偏迹给 $\Psi(X)$。

**定理 32.4（一般有限 Kraus 映射的相对熵单调性）。** 对任意半正定输入 $A,B$ 及 (32.5) 的映射，
$$
 D(\Psi(A)\Vert\Psi(B))\le D(A\Vert B).
 \tag{32.6}
$$

**证明。** 由引理32.3及推论32.2，
$$
 D(\Psi(A)\Vert\Psi(B))
 =D(\operatorname{tr}_{\mathbb C^r}VAV^*
             \Vert\operatorname{tr}_{\mathbb C^r}VBV^*)
 \le D(VAV^*\Vert VBV^*)=D(A\Vert B).
$$
由于已经扩展到半正定输入，嵌入后的零特征值不再造成非法矩阵对数，故所有步骤合法。证毕。

这里的核心是先保持全部矩阵信息的等距嵌入，再丢弃一个因子；如果直接把一般映射视为酉平均就会误以为它必须保持维数或单位矩阵。本定理使用的是 (32.5) 的明确构造，并不把结论不加区别推广至任意正线性映射。

## 32.4　迹距离与二元投影读数

对自伴矩阵 $X$，将其正负谱部分记为 $X_+,X_-\succeq0$，则 $X=X_+-X_-$ 且 $X_+X_-=0$，迹范数为 $\|X\|_1=\operatorname{tr}X_++\operatorname{tr}X_-$。对两个半正定迹一矩阵 $\rho,\sigma$ 定义
$$
 \delta=\frac12\|\rho-\sigma\|_1.
$$
由于 $X=\rho-\sigma$ 的迹为零，正负谱部分的迹均为 $\delta$。令 $P$ 为 $X$ 正谱支撑的正交投影，则 $\operatorname{tr}(PX)=\delta$。而任意 $0\preceq M\preceq I$ 都满足 $\operatorname{tr}(MX)\le\operatorname{tr}X_+=\delta$，因为 $\operatorname{tr}(MX_-)\ge0$、$\operatorname{tr}(MX_+)\le\operatorname{tr}X_+$。故
$$
 \delta=\max_{0\preceq M\preceq I}\operatorname{tr}(M(\rho-\sigma)).
 \tag{32.7}
$$
若 $\rho\ne\sigma$，其正负谱支撑均非空，故 $P$ 不是零或单位投影。

**引理 32.5（迹范数的保迹正映射收缩）。** 任意保持迹的正线性映射 $\Psi$，对自伴 $X$ 满足 $\|\Psi(X)\|_1\le\|X\|_1$；特别映射后的态迹距离不超过输入。

**证明。** 分解 $X=X_+-X_-$，其两个正部分经正映射仍非负，故用迹范数三角不等式和保迹性，
$$
 \|\Psi(X)\|_1\le\|\Psi(X_+)\|_1+\|\Psi(X_-)\|_1
       =\operatorname{tr}X_++\operatorname{tr}X_-=\|X\|_1.
$$
证毕。

这一结论只需正性和保迹性，对一般有限 Kraus 映射当然适用。下节则同时使用了相对熵的更强单调性。

## 32.5　矩阵 Pinsker 不等式及尖锐常数

**定理 32.6（有限维矩阵 Pinsker 不等式）。** 对任意半正定迹一矩阵 $\rho,\sigma$，自然对数下
$$
 D(\rho\Vert\sigma)\ge 2\delta^2
                  =\frac12\|\rho-\sigma\|_1^2 .
 \tag{32.8}
$$
常数 $2$（对应 $\delta=\frac12\|\rho-\sigma\|_1$ 的约定）不能增大。

**证明。** 若相对熵无穷或 $\rho=\sigma$，结论显然。取 (32.7) 的正谱投影 $P$，令 $p=\operatorname{tr}(P\rho)$、$q=\operatorname{tr}(P\sigma)$，则 $p-q=\delta$。将矩阵送到二元对角输出
$$
 \Psi(X)=\operatorname{diag}(\operatorname{tr}(PX),
                             \operatorname{tr}((I-P)X)).
$$
这是 (32.5) 型映射：在 $\operatorname{im}P$ 和 $\ker P$ 各取正交基，分别对每个基向量 $u$ 使用 $|1\rangle\langle u|$ 或 $|2\rangle\langle u|$ 为 Kraus 矩阵。其 $K_j^*K_j$ 和为 $I$，输出确为所示对角矩阵。定理32.4给
$$
 D(\rho\Vert\sigma)\ge
    p\log(p/q)+(1-p)\log((1-p)/(1-q)).
$$
对 $p,q\in(0,1)$，固定 $q$，右侧关于 $p$ 的函数在 $p=q$ 处函数值和一阶导数均为零，其二阶导数 $1/[p(1-p)]\ge4$。因此积分估计给右侧 $\ge2(p-q)^2$，不管 $p-q$ 的符号如何（这里实为非负）。对端点概率的情形，可用 $p_\varepsilon=(1-\varepsilon)p+\varepsilon/2$、$q_\varepsilon=(1-\varepsilon)q+\varepsilon/2$ 延拓：这是共同加单位矩阵再共同归一化的二元情形，由 (32.1) 及相对熵齐次性极限合法，若不满足支撑条件则相对熵为无穷，亦成立。得到 (32.8)。

尖锐性取二维对角态 $\rho=\operatorname{diag}(1/2+h,1/2-h)$、$\sigma=I_2/2$，$0<|h|<1/2$。它们的迹距离 $\delta=|h|$，其相对熵是上述二元函数，二阶展开为 $2h^2+o(h^2)$。比值趋二，说明不能统一增大该常数。证毕。

相对熵即使在某些奇异情形为无穷，也能给一个统一的迹距离下界。下一章将研究反向的连续性问题：若迹距离已经很小，两个有限矩阵态的自身熵究竟可以差多少？

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　秩亏参考的两种情形。** 取 $B=\operatorname{diag}(1,0)$，分别对 $A_1=\operatorname{diag}(1,0)$、$A_2=I_2/2$ 判定支撑关系及相对熵，并核对 (32.1) 的极限。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　嵌入增加零特征值。** 将两个正定的二维态等距嵌入三维的前两个坐标。说明所得三维态为何不再严格正定，但两者相对熵依然等于原相对熵。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　二元投影与迹距离。** 令 $\rho=\operatorname{diag}(3/4,1/4)$、$\sigma=I_2/2$，求正谱投影 $P$、二元读数 $p,q$、迹距离 $\delta$，并给 (32.8) 的下界和实际相对熵。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　共同秩一张量因子。** 若 $\rho,\sigma$ 是二维正定迹一矩阵，$\tau=|e_1\rangle\langle e_1|$ 为另一个空间的秩一态，证明 $D(\rho\otimes\tau\Vert\sigma\otimes\tau)=D(\rho\Vert\sigma)$，并解释为何偏迹掉 $\tau$ 时 (32.3) 取等。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　去掉非对角项。** 对自伴迹零矩阵 $X=\begin{pmatrix}0&c\\\bar c&0\end{pmatrix}$，计算迹范数，并计算将它变为对角部分的映射输出。对 $c\ne0$，是否严格收缩？

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
