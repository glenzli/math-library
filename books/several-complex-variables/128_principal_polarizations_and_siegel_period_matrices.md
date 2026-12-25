# 第一百二十八章　主极化与 Siegel 周期矩阵

上一章用 Riemann 形式把复环面的射影性写成一个整数矩阵条件。但如果格基任意，复结构与整型矩阵仍然混在一起。本章先把主极化的整交错矩阵化成统一的形式，再证明这一条件对复周期矩阵的准确要求：矩阵对称，且虚部严格正定。它们既是几何条件，也是下一章 theta 级数收敛的必要准备。

## 128.1　整交错形式的辛基

设 $\Lambda$ 是秩 $2g$ 的自由整数模，$E:\Lambda\times\Lambda\to\mathbb Z$ 为 unimodular（幺模）交错形式，即 $\lambda\mapsto E(\lambda,\cdot)$ 为到整数对偶模的同构。

**引理 128.1。** 存在整数基 $e_1,\ldots,e_g,f_1,\ldots,f_g$，满足
$$
                 E(e_i,e_j)=E(f_i,f_j)=0,\qquad
                 E(e_i,f_j)=\delta_{ij}.
\tag{128.1}
$$

**证明。** 取一个原始向量 $e$（例如任一整数基向量）。由于 $E$ 给出整数模同构，$E(e,\cdot)$ 也是对偶模中的原始元素；其在任意基上的整数值的最大公约数为 $1$，否则该元素可被一个大于 $1$ 的整数整除。由 Bézout 恒等式存在 $f\in\Lambda$ 使 $E(e,f)=1$。

令 $P=\mathbb Ze+\mathbb Zf$，$P^\perp=\{x:E(x,e)=E(x,f)=0\}$。对任意 $x$ 定义
$$
             x_\perp=x-E(x,f)e+E(x,e)f .
$$
用 $E(e,f)=1$、$E(f,e)=-1$ 验证 $x_\perp\in P^\perp$。因此 $\Lambda=P+P^\perp$；若 $ae+bf$ 落在 $P^\perp$，分别与 $f$ 和 $e$ 配对得到 $a=b=0$，故为直和。这是整数分解，不只是实向量空间的分解。$P^\perp$ 自由（整数自由模的子模自由），秩 $2g-2$；在该整数分解下，$E$ 的矩阵为两个正交块，$P$ 的块行列式为 $1$，原矩阵行列式为单位，故剩余块仍幺模。对剩余块归纳，直到秩为零，得到 (128.1)。证毕。

## 128.2　把前一半周期化成标准基

现在设 $(V/\Lambda,E)$ 是带主极化的复环面。令 $U=\operatorname{span}_{\mathbb R}(e_1,\ldots,e_g)$，由 (128.1) 知 $E|_{U\times U}=0$。若 $0\ne v\in U\cap JU$，可写 $v=Jw$、$w\in U$ 非零，故 $w,Jw$ 都在 $U$，于是 $E(w,Jw)=0$，与 Riemann 正性矛盾。故 $U\cap JU=0$；二者的实维均为 $g$，所以 $V_{\mathbb R}=U\oplus JU$。特别地 $e_1,\ldots,e_g$ 为 $V$ 的复线性基：若 $\sum_j (a_j+ib_j)e_j=0$，则 $U$ 与 $JU$ 的两个分量都为零，各实系数消失。

用此复基识别 $V=\mathbb C^g$，$e_i$ 变成标准向量，后半周期 $f_j$ 作为列向量组成复矩阵 $\Omega=X+iY$、$X,Y$ 为实矩阵。由第 127.1 节的 Hermitian 型 $H$，其在 $e_i$ 基中的矩阵 $G=(H(e_i,e_j))$ 为实对称正定矩阵：虚部因 $E(e_i,e_j)=0$ 消失。对于实部和虚部写成列向量的 $v=a+ib,w=c+id$，
$$
                     E(v,w)=a^{\mathsf T}Gd-b^{\mathsf T}Gc.
\tag{128.2}
$$
使用 $E(e_i,f_j)=\delta_{ij}$ 得 $GY=I$，所以 $Y=G^{-1}$ 也是实对称正定矩阵。使用 $E(f_i,f_j)=0$ 则得到
$$
                    X^{\mathsf T}GY-Y^{\mathsf T}GX=X^{\mathsf T}-X=0 .
$$
因此
$$
                          \Omega^{\mathsf T}=\Omega,\qquad
                                  \operatorname{Im}\Omega>0.
\tag{128.3}
$$

## 128.3　反向构造及参数空间的意义

反过来设 $\Omega=X+iY$ 满足 (128.3)。取 $\Lambda_\Omega=\mathbb Z^g+\Omega\mathbb Z^g$。由于 $Y$ 可逆，若 $m+\Omega n=0$ 且 $m,n$ 为实向量，则虚部 $Yn=0$ 强制 $n=0$，随后 $m=0$，故这些 $2g$ 个向量确实是实基并生成满格。设
$$
            H(v,w)=v^{\mathsf T}Y^{-1}\bar w,\qquad
            E(v,w)=-\operatorname{Im}H(v,w).
$$
由 $Y$ 正定，$H$ 正定；从 (128.2) 直接得
$$
                  E(m+\Omega n,m'+\Omega n')
                           =m^{\mathsf T}n'-n^{\mathsf T}m'
\tag{128.4}
$$
（其中 $X$ 的两项由于对称性抵消）。所以 $E$ 在格上整，且其矩阵在该格基下为 $\left(\begin{smallmatrix}0&I\\-I&0\end{smallmatrix}\right)$，显然具有整数逆，故为主极化。

满足 (128.3) 的矩阵空间称为 Siegel 上半空间 $\mathfrak H_g$。它是 $\mathbb C$ 上对称矩阵空间中的开集，因为对称正定实矩阵条件为开条件。因此其复维为 $g(g+1)/2$。当 $g=1$，即普通上半平面；当 $g>1$，对称性是非平凡限制。以上建立的是带所选辛基的主极化环面的周期矩阵表示；去掉基的选取需要继续识别整辛群作用，不能直接把 $\mathfrak H_g$ 当成无标记主极化环面的模空间。

## 128.4　归一化变化的两个基本例子

保持同一 $e_i$，将 $f_j$ 改为 $f_j+\sum_i M_{ij}e_i$，其中 $M$ 是整数矩阵。新基的配对满足 $E(e_i,f_j')=\delta_{ij}$，而 $E(f_i',f_j')=M_{ji}-M_{ij}$，因此当且仅当 $M=M^{\mathsf T}$ 时新基为辛基；此时新周期矩阵为 $\Omega+M$。

另一个基本变化是 $e_j'=f_j,\ f_j'=-e_j$。交错性保证这也是辛基。由于 $\Omega$ 的列向量 $f_j$ 是复基（按第 128.2 节对新基重复论证，或由下方的可逆性），在新基中周期矩阵为 $-\Omega^{-1}$。直接看可逆性：若 $\Omega v=0$ 对某个非零复向量 $v$ 成立，则 $0=v^*\Omega v$，但虚部为 $v^*Yv>0$，矛盾。逆矩阵对称，且
$$
           \operatorname{Im}(-\Omega^{-1})
                             =(\Omega^{-1})^* Y\Omega^{-1}>0.
$$
这是由 $\Omega-\Omega^*=2iY$ 左乘 $(\Omega^{-1})^*$、右乘 $\Omega^{-1}$ 得到的恒等式。故两种周期变换都保持 $\mathfrak H_g$，并且改变的是同一个带极化环面的整数辛基，而不是新的几何对象。

## 习题

<div data-mb-exercise="ch128-ex01">

**练习 128.1。** 设 $E$ 为标准辛矩阵对应的交错形式，$e=e_1+e_2,\ f=f_1$（$g\ge2$）。对 $x=e_2+f_1+2f_2$ 计算引理 128.1 的正交投影 $x_\perp$，验证两配对为零。

</div>

<div data-mb-exercise="ch128-ex02">

**练习 128.2。** 对 $\Omega=\left(\begin{smallmatrix}i&1\\1&2i\end{smallmatrix}\right)$ 检查其位于 $\mathfrak H_2$，求 $G$，并求 $E(e_1+f_2,e_2+f_1)$。

</div>

<div data-mb-exercise="ch128-ex03">

**练习 128.3。** 对 $\Omega=\left(\begin{smallmatrix}i&1\\0&i\end{smallmatrix}\right)$，其虚部为正定。解释为什么这一矩阵不是主极化的归一化周期矩阵，并直接计算按 $G=I$ 的 $E(f_1,f_2)$。

</div>

<div data-mb-exercise="ch128-ex04">

**练习 128.4。** 当 $g=1$ 时设 $\tau=2+i$，计算 $-\tau^{-1}$ 的实部、虚部并核对 (128.4) 的基本格交数在基变换下不变。

</div>

<div data-mb-exercise="ch128-ex05">

**练习 128.5。** 证明 $\mathfrak H_g$ 为凸集，计算 $g=4$ 时的复维及实维，说明凸性为何不能推出所有无标记的主极化环面彼此同构。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十八章)
