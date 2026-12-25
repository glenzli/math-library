# 第二十六章　密度矩阵已经有零特征值，还能否定义局部可测信息

第十四章的对称对数导数（SLD）用满秩密度矩阵作为出发点，因而其 定义矩阵方程有唯一解。不过有限维量子状态空间的边界包含纯态和其它秩亏状态；当某个特征值恰为零时，双线性配对可能退化，某些测量结果的概率也可能为零。本章分析双侧可微状态曲线允许的一阶切向量，证明相应 SLD 的存在性与非唯一性，并区分在基点有定义的常规 Fisher 信息和概率为零时的二阶变化。

## 26.1　双侧切向量在核空间必须没有一阶质量变化

设 $\rho(t)$ 是 $|t|<\delta$ 上可微的有限维密度矩阵曲线，即每个 $\rho(t)$ 自伴半正定且迹为一。令 $\rho=\rho(0)$、$X=\rho'(0)$，$P$ 为 $\rho$ 的支撑空间（非零谱空间）上的正交投影，$Q=I-P$ 为核空间上的正交投影。写成支撑与核的分块形式：
$$
 \rho=\begin{pmatrix}A&0\\0&0\end{pmatrix},
 \qquad A>0\text{ 在 }P\mathcal H\text{ 上},\quad
 X=\begin{pmatrix}B&C\\C^*&D\end{pmatrix}.
 \tag{26.1}
$$
这里 $X$ 自伴、$\operatorname{Tr}X=0$。若核空间为零，涉及它的块均看作空块。

**定理 26.1（双侧一阶状态切向量）。** 任意上述曲线的 $X$ 必满足 $QXQ=0$（即 $D=0$）。反过来，任意满足 $X=X^*$、$\operatorname{Tr}X=0$、$QXQ=0$ 的矩阵，都是某条双侧光滑的状态曲线在 $\rho$ 处的导数；该曲线还可取在一个固定秩的状态层内。

**证明。** 对每个 $v\in Q\mathcal H$，实函数 $\langle v,\rho(t)v\rangle$ 非负，且在 $t=0$ 等于零，因此双侧可微性给 $\langle v,Xv\rangle=0$。对自伴矩阵用极化恒等式，得到其在核空间上的压缩为零。

反向取 (26.1) 的 $D=0$，对充分小的正负 $t$，$A_t=A+tB$ 仍正定。定义
$$
 R(t)=
 \begin{pmatrix}
    A_t&tC\\ tC^*&t^2 C^*A_t^{-1}C
 \end{pmatrix}.
 \tag{26.2}
$$
其 Schur 补恰为零，故整个矩阵半正定且秩等于 $A_t$ 的秩。它光滑、$R(0)=\rho$、$R'(0)=X$。迹在零点为一且导数为零，故归一化曲线 $\rho(t)=R(t)/\operatorname{Tr}R(t)$ 合法，其零点导数仍为 $X$，秩保持不变。$\square$

这说明一阶非对角支撑–核耦合完全可以非零；它表示支撑方向本身的改变，而不是核块在一阶凭空增加概率。若只允许 $t\ge0$，则证明中的极小点只有单侧，不能推出 $D=0$。例如 $\rho(t)=\operatorname{diag}(1-t,t)$（$0\le t\le1$）在零处的右导数有非零的核块。

## 26.2　退化 SLD 方程与唯一的信息二次型

SLD 是自伴矩阵 $L$，满足
$$
 X=\tfrac12(\rho L+L\rho).
 \tag{26.3}
$$
在 $\rho$ 的特征基中记 $\rho=\operatorname{diag}(p_1,\ldots,p_n)$，$p_i\ge0,\sum_i p_i=1$。

**定理 26.2（SLD 在边界态的解与信息）。** 自伴方程 (26.3) 有解当且仅当 $QXQ=0$。有解时，可以选择
$$
 L_{ij}=
 \begin{cases}
 2X_{ij}/(p_i+p_j),&p_i+p_j>0,\\
 0,&p_i+p_j=0;
 \end{cases}
 \tag{26.4}
$$
全部自伴解只相差任意核块 $QLQ$。它们的二次信息完全相同：
$$
 \mathcal I_{\rm SLD}(\rho;X)=\operatorname{Tr}\rho L^2
       =2\sum_{i,j:\ p_i+p_j>0}\frac{|X_{ij}|^2}{p_i+p_j}
       =\operatorname{Tr}XL.
 \tag{26.5}
$$

**证明。** 将 (26.3) 写在特征基中，逐项得到 $X_{ij}=(p_i+p_j)L_{ij}/2$。当 $p_i+p_j=0$ 时右端恒为零，所以要求相应 $X_{ij}=0$；当权重正时解唯一为 (26.4)，并因 $X$ 自伴而保持共轭对称。自由的零权块可任取自伴值。又
$$
 \operatorname{Tr}\rho L^2=\sum_{i,j}p_i |L_{ij}|^2
   =\frac12\sum_{i,j}(p_i+p_j)|L_{ij}|^2,
$$
最后一步交换 $i,j$ 并用 $L$ 自伴。代入 (26.4) 得中间的谱和，零权块完全不参与。将 (26.3) 左乘 $L$ 并取迹，使用迹的循环性得 $\operatorname{Tr}XL=\operatorname{Tr}\rho L^2$。$\square$

可见虽然 SLD 算符不再唯一，真正由一阶状态变化定义的二次型却仍然唯一。对不能满足 $QXQ=0$ 的单侧切向量，不能把零权块随意忽略后声称得到该方向的 SLD；原方程根本没有解。

## 26.3　有零概率结果的测量如何定义常规信息

有限 POVM 为正半定效应 $E_a$ 的集合，满足 $\sum_a E_a=I$。在基点的概率与导数分别为
$$
 r_a=\operatorname{Tr}\rho E_a,\qquad
 r'_a=\operatorname{Tr}X E_a.
$$
双侧可微曲线下若 $r_a=0$，则 $r'_a=0$（非负概率有内部极小值）。定义基点的常规一阶 Fisher 信息
$$
 \mathcal I_{\rm reg}(E;\rho,X)=
             \sum_{a:\ r_a>0}\frac{(r'_a)^2}{r_a}.
 \tag{26.6}
$$
这是一条明确约定：只累加在基点概率正的结果。它不等于在附近参数点计算的 Fisher 信息再取极限这一可能不同的量。

**定理 26.3（常规信息的可达上界）。** 对双侧可微状态曲线的任意有限 POVM，
$$
 \mathcal I_{\rm reg}(E;\rho,X)\le\mathcal I_{\rm SLD}(\rho;X),
 \tag{26.7}
$$
且某个投影测量取得等号（选择 (26.3) 的任意自伴解 $L$ 的谱测量）。

**证明。** 由 (26.3)，$r'_a=\operatorname{Re}\operatorname{Tr}\rho L E_a$。对 $r_a>0$，将该迹视为两个矩阵 $E_a^{1/2}\rho^{1/2}$ 与 $E_a^{1/2}L\rho^{1/2}$ 的 Hilbert–Schmidt 内积的实部（或其共轭），得到
$$
 |r'_a|^2\le
      \operatorname{Tr}(\rho E_a)\operatorname{Tr}(\rho L E_a L).
$$
故每个正概率结果的得分项至多 $\operatorname{Tr}(\rho L E_a L)$。这些数均非负；对所有结果求和，即使把零概率结果的右侧也加进去，仍得到 $\operatorname{Tr}\rho L^2$，证明 (26.7)。

若 $E_a$ 是 $L$ 的谱投影、对应特征值 $\ell_a$，则 $LE_a=E_aL=\ell_a E_a$，故 $r'_a=\ell_a r_a$。常规信息等于 $\sum_{r_a>0}\ell_a^2 r_a$，零概率项可补上而不改变和；总和即 $\operatorname{Tr}\rho L^2$。$\square$

这个上界仍然是对一阶正规统计量的最优测量结论。它没有说基点为零概率的结果永远没有信息。例如 $\rho(t)=\operatorname{diag}(1-t^2,t^2)$ 在 $t=0$ 处有 $X=0$，所以所有常规 Fisher 信息为零。但在 $0<|t|<1$，对标准基测量的 Fisher 信息为
$$
 \frac{(-2t)^2}{1-t^2}+\frac{(2t)^2}{t^2}
                  =\frac4{1-t^2}\ \longrightarrow4 .
$$
这种界面处不连续不是对定理26.3的反例，因为两者在不同的参数点及不同的概率支撑上计算。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　纯态的支撑旋转。** 对 $\rho=\operatorname{diag}(1,0)$、$X=\begin{pmatrix}0&c\\\bar c&0\end{pmatrix}$，写出所有 SLD 解以及其公共信息值。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　核块出现线性变化的单侧例子。** 对 $\rho(t)=\operatorname{diag}(1-t,t)$，$t\ge0$，证明零点右导数不满足双侧切向量条件，也无有限 SLD 解，并算标准基测量在 $0<t<1$ 的 Fisher 信息。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　由切向量构造真实曲线。** 对 $\rho=\operatorname{diag}(1,0)$ 与习题26.1的 $X$，将 (26.2) 的构造写成二阶矩阵并归一，验证它在零点的导数。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　秩二态与一条支撑–核耦合。** 取 $\rho=\operatorname{diag}(1/3,2/3,0)$，$X=a(e_1e_3^*+e_3e_1^*)$，$a\in\mathbb R$。求一个 SLD 及 (26.5) 的值。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　对角的标准基测量能看见什么。** 对习题26.1的纯态和切向量，计算标准基投影测量的常规 Fisher 信息，判断何时达到 (26.7) 的上界。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
