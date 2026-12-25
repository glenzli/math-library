# 第二十六章　量子态不能先读一遍再修，怎样只知道错在哪里

三份经典记录有一份翻转，可以查哪一位不同，再用多数决定原值。若想保护的是 $\alpha|0\rangle+\beta|1\rangle$，直接读出每位会毁掉要保护的叠加。真正可行的办法是让不同错误把整个编码空间送进不同的子空间，先问系统落在哪个子空间，再把它送回去。这个问题不需要猜原始态，也能用一个矩阵条件完全判定。我们将用有限维 Kraus 表示证明必要性和充分性，并看清三比特重复码保护的是哪一类错误，不保护哪一类。

## 26.1　恢复的是整个量子态，不是两个基态标签

设 $\mathcal H_L$ 为逻辑 Hilbert 空间，维数 $d$，编码等距嵌入为 $V:\mathcal H_L\to\mathcal H_P$，因此 $V^\dagger V=I_L$，码空间投影为 $P=VV^\dagger$。噪声通道把物理空间送到另一有限维空间 $\mathcal H_B$，有 Kraus 表示
$$
 \mathcal N(A)=\sum_a E_a A E_a^\dagger,\qquad
 \sum_a E_a^\dagger E_a=I_P.
$$
称编码能精确校正该噪声，若存在不依赖于输入态的完全正、保迹恢复通道 $\mathcal R:\mathcal B(\mathcal H_B)\to\mathcal B(\mathcal H_L)$，使得
$$
 (\mathcal R\circ\mathcal N)(V A V^\dagger)=A
       \quad\text{对所有 } A\in\mathcal B(\mathcal H_L).
\tag{26.1}
$$
只要求对所有密度算子成立也等价：密度算子的线性跨度是整个算子空间。于是恢复不仅对原态成立，把它与别的系统纠缠之后也成立，因为恒等式可以张量乘上任意参考系统的恒等通道。仅验证两个基态被送回原样则远不够，非对角矩阵元可能已经丢失。

## 26.2　把错误交叠压缩到码空间

**定理 26.1（Knill–Laflamme 判据）。** 噪声可由上述编码精确校正，当且仅当存在标量矩阵 $C=(c_{ab})$ 满足
$$
 V^\dagger E_a^\dagger E_b V=c_{ab} I_L
      \quad\text{对所有 }a,b .
\tag{26.2}
$$
在成立时 $C$ 为半正定 Hermitian 矩阵，迹为一。条件等价于 $P E_a^\dagger E_b P=c_{ab}P$。

**证明。** 先证必要性。设恢复有 Kraus 算子 $R_j$，合成通道的算子为 $F_{ja}=R_jE_aV$。将式 (26.1) 用于单位向量 $x$ 的纯态，得到
$$
 \sum_{j,a}|F_{ja}x\rangle\langle F_{ja}x|=|x\rangle\langle x|.
$$
对任意与 $x$ 正交的向量取二次型，左边每项都非负，故每个 $F_{ja}x$ 都在 $x$ 所张成的直线上。一个线性算子若让每条直线都不变，必是标量算子：先在基向量上各有一个标量，再用任意两个基向量之和迫使两个标量相同。写 $F_{ja}=f_{ja}I_L$。由 $\sum_j R_j^\dagger R_j=I_B$，
$$
 V^\dagger E_a^\dagger E_b V
    =\sum_j F_{ja}^\dagger F_{jb}
    =\left(\sum_j\overline{f_{ja}}f_{jb}\right)I_L.
$$

反过来，设 (26.2) 成立。任选一个单位逻辑向量 $x$，$C$ 是向量族 $(E_a V x)_a$ 的 Gram 矩阵，所以 Hermitian 半正定；其迹由噪声的保迹条件等于一。取酉矩阵 $U$ 使 $U^\dagger C U=\operatorname{diag}(p_s)$，新 Kraus 算子 $G_s=\sum_a E_a U_{as}$ 仍描述同一个噪声，并有
$$
            V^\dagger G_s^\dagger G_t V=p_s\delta_{st}I_L .
$$
忽略所有 $p_s=0$ 的项（此时 $G_sV=0$）。记 $W_s=G_sV/\sqrt{p_s}$，则每个 $W_s$ 是等距嵌入，不同 $s$ 的像两两正交。令 $\Pi_s=W_sW_s^\dagger$，$\Pi_\perp=I_B-\sum_s\Pi_s$。定义
$$
 \mathcal R(Y)=\sum_{s:p_s>0} W_s^\dagger Y W_s+
                     \operatorname{tr}(\Pi_\perp Y)\tau_L ,
\tag{26.3}
$$
其中 $\tau_L$ 为任意固定密度算子。每项完全正，后一项对应在剩余子空间取迹并制备固定态；求迹得到 $\operatorname{tr}(Y)$，因此是通道。将 $Y=\sum_s p_s W_s A W_s^\dagger$ 代入，只留下同一 $s$ 的配对；由于 $\sum_s p_s=1$，恢复结果恰为 $A$。

从证明可见，原来列出的两种错误未必能在码态上区分，其交叠可以非零；要求的是交叠不含任何区分逻辑方向的成分。对角化后的正交子空间能用于读取**错误征状**，读到的是 $s$，其概率为 $p_s$，不读取逻辑振幅。由于有 $\operatorname{rank}C$ 个维数 $d$ 的正交像空间，必要的输出空间大小是 $d\,\operatorname{rank}C\le\dim\mathcal H_B$，这里数的不是最初 Kraus 表里写了多少项。原始判据见 [Knill 和 Laflamme 的论文](https://doi.org/10.1103/PhysRevA.55.900)。

## 26.3　三比特重复码能修一种翻转

用 $|0_L\rangle=|000\rangle$，$|1_L\rangle=|111\rangle$ 编码。令 $X_j$ 翻转第 $j$ 个计算基比特，$X_0=I$。四个空间 $X_j\mathcal C$ 由四对互不重叠的计算基向量张成，覆盖三比特空间的全部八个维数，因此
$$
 V^\dagger X_j^\dagger X_\ell V=\delta_{j\ell}I_L
       \qquad (0\le j,\ell\le3).
$$
若条件是至多有一个位置发生这种翻转，读取四个子空间之一再反翻相应位置，即可保护整个逻辑量子态。由 (26.2) 的双线性结构，仍可校正在 $I,X_1,X_2,X_3$ 的线性跨度中选取 Kraus 算子的任何保迹噪声；例如错误在逻辑态的两部分上不需要分别进行经典抽样。这里的条件不是「能修任意单比特噪声」：单个 $Z_j$ 对 $|0_L\rangle$ 不变、对 $|1_L\rangle$ 改符号，和无错误一同出现时 $V^\dagger I^\dagger Z_jV$ 并不是标量矩阵。

可以算一个未必至多一次翻转的模型。各物理比特独立以概率 $p$ 翻转，仍用上述征状恢复。重量为二的翻转与它的重量为一的补集给出同一子空间，解码时补集再翻一次，合成效果是全翻 $X_1X_2X_3$；重量为三的翻转落在原码空间，也相当于逻辑翻转。因而解码后的通道是逻辑比特翻转通道，翻转概率为
$$
 p_L=3p^2(1-p)+p^3=3p^2-2p^3.
\tag{26.4}
$$
误差由一阶变成二阶，是因为此模型下需要两处同时出错才不能被当前判据分辨，不是因为任何小噪声都一定被二次压低。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　矩阵的秩，而不是表的长度。** 若 (26.2) 成立，证明 $C$ 是 Gram 矩阵并有 $\operatorname{tr}C=1$，再从对角化得到输出空间维数下界。把一个 Kraus 算子 $E$ 换成两项 $E/\sqrt2,E/\sqrt2$ 为什么不增加所需维数？

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　基态不变不等于恒等。** 给一个保持比特计算基的两个纯态、却改变 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 的保迹通道。说明为什么恒等通道的任何 Kraus 算子确实必须是标量乘恒等。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　有记录，却没有读出逻辑值。** 列出三比特重复码的四个错误征状对应的基向量对。说明对一个叠加逻辑态读取子空间标签后，如何还原它的振幅和相位。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　翻转率真的变小了吗。** 重新算出独立翻转率 $p$ 下的 $p_L$。求严格改善 $p_L<p$ 的 $p\in[0,1]$，并算出 $p=1/10$ 时的结果。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　相位噪声没有被同一方案纠正。** 对三比特重复码考虑只在「无错误」和「在第一位施加 $Z_1$」之间随机选择的噪声，两种事件的概率都非零。用 (26.2) 判定是否存在任何精确恢复，不限于本章构造的征状恢复。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
