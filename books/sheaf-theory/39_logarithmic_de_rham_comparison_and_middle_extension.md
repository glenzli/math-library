# 第三十九章　对数 de Rham 复形的哪一部分是中间延拓

同一份穿孔圆盘的局部系统，上一章可以用规范的全纯束与对数联络代替。不过这个对数复形在原点留有多少上同调，以及它究竟等于哪一种层延拓，还需要比较自然映射，而不只是比较两个维数。本章先用幂级数消去正幂，再沿圆周积分算出比较映射；只把一次项的留数限制在一个具体子空间，就得到中间延拓。

## 39.1　正幂可解，常数项留下两个向量空间

设 $j:\Delta^\times\hookrightarrow\Delta$，$L$ 为秩有限的复局部系统，规范延拓写作 $\overline E=\mathcal O_\Delta\otimes V$、$\nabla=d-R\,dz/z$，其中 $R$ 的谱在上一章的 $\Sigma$ 内。取对数 de Rham 复形
$$
 \mathcal D_{\log}=
 [\overline E\xrightarrow{\nabla}
   \overline E\otimes\Omega^1_\Delta(\log0)]_{0,1}.
\tag{39.1}
$$
$\Omega^1_\Delta(\log0)$ 由 $dz/z$ 全纯地生成。在穿孔盘的每个小单连通开上用水平标架，联络变成普通导数，因而该复形解析 $L$。这样由开嵌入的伴随给自然比较映射 $\mathcal D_{\log}\to Rj_*L$。

在原点的全纯芽中，写 $f(z)=\sum_{h\ge0}v_hz^h$，则
$$
 \nabla f=\sum_{h\ge0}(hI-R)v_h z^h\,\frac{dz}{z}.
\tag{39.2}
$$
对 $h\ge1$，$hI-R$ 可逆，其逆的范数有统一上界（大 $h$ 用 Neumann 级数，其余有限个单独看）。给一个收敛级数的正幂部分，逐项乘逆矩阵不降低其正的收敛半径，所以这不只是形式幂级数的消元。原点茎的复形只剩常数项 $[V\xrightarrow{-R}V]$，上同调为 $\ker R$ 与 $V/RV$。

另一方面 $Rj_*L$ 的茎由第三十六章给成 $\ker(T-I)$ 与 $V/(T-I)V$，其中 $T=e^{2\pi iR}$。因
$$
 T-I=R\,\Psi(R),\qquad \Psi(w)=\frac{e^{2\pi i w}-1}{w},\quad\Psi(0)=2\pi i,
$$
而 $\Psi$ 在 $\Sigma$ 内不消失，$\Psi(R)$ 可逆。因此两份核、余核有同样的底空间。还须确认前段写出的自然比较确实在这些空间上是同构。

## 39.2　一份对数形式怎样读成圆周余圈

**定理 39.1（圆盘上的对数比较）。** $\mathcal D_{\log}\to Rj_*L$ 是拟同构。

**证明。** 在开层已经是同构于 $L$ 的复形，只需核对原点。零次上同调的代表是满足 $Rv=0$ 的常数水平截面，限制为不变向量。反过来任一 $T$-不变向量恰在 $\ker R$ 中，所以零次比较是同构。

对一次项，取恒定系数 $v\,dz/z$ 代表 $V/RV$ 中的类。选基点 $z_0$ 在穿孔盘内，在对数覆盖用 $w=\log(z/z_0)$，此基点的水平标架由 $e^{wR}$ 给出。于是该形式在水平标架里写作 $e^{-wR}v\,dw$。切开圆周后取一个原函数，原函数在一圈后的差为
$$
 M(R)v,\qquad
 M(R)=\int_0^{2\pi i}\! e^{-sR}\,ds .
\tag{39.3}
$$
在用这一方向的覆盖标架作胞腔上链时，这个差值是一次上链；若更换原函数的初值，只会多一个 $(T^{-1}-I)$ 的像，这是在切口两端比较同一个平行常数时产生的差。故 (39.3) 在 $V/(T^{-1}-I)V=V/(T-I)V$ 中正是比较映射给出的类。对于常数代表变动 $v\mapsto v+Rw$，有 $M(R)R=I-e^{-2\pi iR}$，也直接说明它在余核上良定义。函数 $M(w)=(1-e^{-2\pi i w})/w$（$M(0)=2\pi i$）在规范条带不为零，所以 $M(R)$ 可逆并与 $R$ 交换，在余核上给同构。没有其他次数的上同调，因此自然比较为拟同构。$\square$

## 39.3　中间延拓只保留能由常数微分到的留数

令 $\mathcal F^1\subseteq\overline E\otimes\Omega^1_\Delta(\log0)$ 为满足给定对数形式在 $0$ 的留数落在 $RV$ 中的子层。这里 $RV$ 是留数算子的像；换全纯标架会同时变换形式留数及这个像，所以条件与标架无关。由 (39.2)，$\nabla\overline E\subseteq\mathcal F^1$，故有子复形
$$
 \mathcal D_{\rm mid}=[\overline E\xrightarrow{\nabla}\mathcal F^1]_{0,1}.
$$
原点又可消去所有正幂，此时剩下 $[V\xrightarrow{-R}RV]$，一次上同调确为零；零次仍是 $\ker R$。在开层，该约束没有改变复形。因此 $\mathcal D_{\rm mid}$ 只在零次有上同调层，它的水平截面限制到开层给一个到 $j_*L$ 的态射，在原点是 $\ker R\to\ker(T-I)$ 的同构，故 $\mathcal D_{\rm mid}\simeq j_*L$。由第三十六章，
$$
 \mathcal D_{\rm mid}[1]\simeq j_{!*}(L[1]).
$$
整个对数复形比它多的，正是点上 $V/RV$ 的一次项。一般的正则奇点对数比较可参照 [Deligne 的原著](https://publications.ias.edu/node/355)；这里用级数和圆周积分证明的是一维、所选条带内的情况。

## 习题

[查看本章题解](SOLUTIONS.md#第三十九章)

<div data-mb-exercise="ch39-ex01">

**练习 39.1。** 取 $R=\operatorname{diag}(0,1/3,1/3)$，写出 $\mathcal D_{\log}$ 在原点的两次上同调并给出代表；再算 $\mathcal D_{\rm mid}$ 在原点的上同调。

</div>

<div data-mb-exercise="ch39-ex02">

**练习 39.2。** 取秩一 $R=1/3$，显式解 $z f'-Rf=g(z)$ 的全纯芽。由此判断三种延拓在此例是否同构。

</div>

<div data-mb-exercise="ch39-ex03">

**练习 39.3。** 对 $Re_1=0,Re_2=e_1$，计算 $M(R)$，并说明一次上同调的生成元怎样映到单值化的余核。

</div>

<div data-mb-exercise="ch39-ex04">

**练习 39.4。** 若不选择规范条带而取秩一 $R=-1$，原点的对数 de Rham 茎上同调是什么？与同一穿孔系统的 $Rj_*$ 比较，判断规范条带条件在这里是否可删。

</div>

<div data-mb-exercise="ch39-ex05">

**练习 39.5。** 在 $\mathbf P^1\setminus\{0,\infty\}$ 的平凡线丛上取 $\nabla=d-\tfrac13\,dz/z$。分别在两个缺点求规范方程留数，并求延拓全纯线丛的次数。提示：无穷远用 $w=1/z$，局部可重选一个在穿孔盘可逆的标架。

</div>
