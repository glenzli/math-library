# 第三章　移位、映射锥与长正合列

把整数上的乘 $m$ 映射看成集中在次数零的复形之间的链映射。取 $m\ge2$，它的核为零，余核是 $\mathbb Z/m$。前一章的两项复形 $P(m)$ 在相邻两个次数分别记录这两个对象。从一般链映射得到一个类似的复形，需要把源复形抬高一次，并给抬高之后的那组微分换号。换号使新增的跨分量箭头与原有微分相消。

## 3.1 移位与映射锥的微分

固定阿贝尔范畴 $\mathcal A$，仍用降次数的复形。对整数 $k$，定义移位

$$
(C[k])_n=C_{n-k},\qquad d^{C[k]}_n=(-1)^k d^C_{n-k}.
$$

两个相邻微分的复合乘上 $(-1)^{2k}$，故仍为零。移位将原复形的 $n-k$ 次循环与边界送到新复形的 $n$ 次，给出自然同构 $H_n(C[k])\cong H_{n-k}(C)$。移位态射取 $f[k]_n=f_{n-k}$，同一个 $(-1)^k$ 出现在链映射方块的两边。

**定义 3.1（映射锥）**　链映射 $f:C\to D$ 的映射锥 $\operatorname{Cone}(f)$ 在次数 $n$ 为 $D_n\oplus C_{n-1}$，微分为

$$
d_n(x,y)=(d^D_nx+f_{n-1}y,\ -d^C_{n-1}y).
$$

这里以及后文一般范畴中写出的二元组公式都是双积矩阵的记法，也可以将 $(x,y)$ 读作同一个测试对象送到两个分量的一对态射。连续施加两个微分时，第一分量中来自跨分量箭头的两项为 $d^D_{n-1}f_{n-1}y-f_{n-2}d^C_{n-1}y=0$，两项纯微分复合也为零。因而得到逐次分裂的复形短正合列

$$
0\longrightarrow D\longrightarrow\operatorname{Cone}(f)
\longrightarrow C[1]\longrightarrow0.
$$

这两个箭头分别是第一分量的包含与第二分量的投影。对集中在次数零的乘 $m$ 映射，锥在次数 $1,0$ 上的唯一可能非零微分正是乘 $m$。

若有 $u:C\to C'$、$v:D\to D'$ 与 $g:C'\to D'$，并且选定 $vf-gu=d^{D'}h+hd^C$，则锥之间有链映射
$$
\operatorname{Cone}(f)\longrightarrow\operatorname{Cone}(g),\qquad
(x,y)\longmapsto(vx+h_{n-1}y,uy).
$$
先取源锥的微分再应用此映射，第一分量为 $v d^D x+vfy-hd^C y$；反过来取目标微分，得到 $d^{D'}vx+d^{D'}hy+guy$。两式由所给同伦相等，第二分量由 $u$ 的链条件相等。若原方块严格交换，可取 $h=0$。这给出了在锥上比较同调时可直接代入的映射。

## 3.2 同调长正合列

**定理 3.2（复形短正合列的连接态射）**　设 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$ 为复形列，每个次数上的模态射列或阿贝尔范畴态射列均为短正合。则存在自然的 $\partial:H_n(C)\to H_{n-1}(A)$，使

$$
\cdots\longrightarrow H_n(A)\xrightarrow{H_n(i)}H_n(B)
\xrightarrow{H_n(p)}H_n(C)\xrightarrow{\partial}H_{n-1}(A)
\longrightarrow\cdots
$$

在每个次数都正合。

**证明**　沿 $Z_n(C)\to C_n$ 拉回 $p_n:B_n\to C_n$。写投影为 $j:P\to B_n$ 和满态射 $r:P\to Z_n(C)$，满性由第一章引理 1.6 给出。这里 $B_n$ 表示中间复形在次数 $n$ 的对象，边界对象记为 $B_n(B)$。因为 $p_{n-1}d^B_nj=0$，存在唯一 $a:P\to A_{n-1}$ 使 $i_{n-1}a=d^B_nj$。再由 $i_{n-2}d^A_{n-1}a=0$，$a$ 经过 $Z_{n-1}(A)$。

令 $\sigma:P\to Z_{n-1}(A)$ 为 $a$ 的分解，$k:\ker r\to P$ 为核箭头。由 $p_njk=z_{C,n}rk=0$，可写 $jk=i_n u$。于是

$$
i_{n-1}ak=d^B_njk=d^B_n i_n u=i_{n-1}d^A_nu.
$$

消去 $i_{n-1}$ 得 $ak=d^A_nu$，故 $\pi_{A,n-1}\sigma k=0$。由于 $r$ 为其核的余核，存在唯一 $\partial_Z:Z_n(C)\to H_{n-1}(A)$ 使 $\partial_Z r=\pi_{A,n-1}\sigma$。

再检查 $\partial_Z$ 消去 $\beta_{C,n}:B_n(C)\to Z_n(C)$。从 $B_{n+1}$ 出发的两个态射

$$
d^B_{n+1}:B_{n+1}\to B_n,\qquad
\beta_{C,n}e_{C,n}p_{n+1}:B_{n+1}\to Z_n(C)
$$

沿 $p_n$、$z_{C,n}$ 复合后相等，故给出 $v:B_{n+1}\to P$。因为 $d^B_njv=d^B_nd^B_{n+1}=0$，有 $av=0$，进而 $\sigma v=0$。这使

$$
\partial_Z\beta_{C,n}e_{C,n}p_{n+1}
=\partial_Zrv=\pi_{A,n-1}\sigma v=0.
$$

$e_{C,n}p_{n+1}$ 为满态射，故 $\partial_Z\beta_{C,n}=0$。于是 $\partial_Z$ 唯一下降为 $\partial$，满足 $\partial\pi_{C,n}=\partial_Z$。对模，公式是

$$
\partial[c]=[a],\qquad p_n b=c,\qquad i_{n-1}a=d^B_n b.
$$

这个公式也适用于一般范畴的测试态射，式中的代表、提升或边界原像在必要时沿满态射更换定义域。是否在像中由第一章引理 1.7 检测。三个相邻复合为零。$pi=0$ 给出 $H(p)H(i)=0$，来自 $B$ 的循环可用循环本身提升，故 $\partial H(p)=0$，而 $ia$ 为边界，故 $H(i)\partial=0$。

- 若 $[a]$ 被 $H_n(i)$ 消去，则 $i a=d^B_{n+1}b$，其中 $a$ 是 $A$ 的 $n$ 次循环。$p b$ 在次数 $n+1$ 是循环，$\partial[pb]=[a]$。
- 若 $[b]$ 被 $H_n(p)$ 消去，则 $p b=d^C_{n+1}c$。沿 $p_{n+1}$ 提升 $c$ 为 $b_1$。$b-d^B_{n+1}b_1$ 被 $p_n$ 消去，所以等于 $ia$。它还是循环，且 $i$ 为单态射，故 $a$ 为循环。于是 $[b]=H_n(i)[a]$。
- 若 $[c]$ 被 $\partial$ 消去，提升 $c$ 为 $b$ 后可写 $d^B_n b=i d^A_n a_1$。则 $b-i a_1$ 是循环，且仍映到 $c$，故 $[c]$ 来自 $H_n(B)$。

设 $(f_A,f_B,f_C)$ 是两个短正合复形列之间的态射，目标列的各对象与箭头加波浪号。复合 $f_{B,n}j$ 和 $(f_C)_{Z,n}r$ 给出 $F:P\to\widetilde P$，使 $\widetilde r F=(f_C)_{Z,n}r$。由

$$
\widetilde i_{n-1}\widetilde a F
=d^{\widetilde B}_n f_{B,n}j
=f_{B,n-1}d^B_nj
=\widetilde i_{n-1}f_{A,n-1}a
$$

与 $\widetilde i_{n-1}$ 的单态射性，得到 $\widetilde\sigma F=(f_A)_{Z,n-1}\sigma$。因此

$$
\widetilde\partial\,H_n(f_C)\,\pi_{C,n}r
=\pi_{\widetilde A,n-1}\widetilde\sigma F
=H_{n-1}(f_A)\,\partial\,\pi_{C,n}r.
$$

$\pi_{C,n}r$ 是满态射，可以消去，所求自然方块交换。证毕。

**例 3.1（逐次分裂时的连接态射）**　把两个 $\mathbb Z$ 分别放在次数零与次数一，记为 $A$ 与 $C$。以 $P(m)$ 为中项 $B$，次数零取 $i_0=1$，次数一取 $p_1=1$，得到逐次分裂的短正合复形列。$C_1$ 的循环 $1$ 提升为 $B_1$ 的 $1$，施加微分后得到 $i_0(m)$，故 $\partial:H_1(C)\to H_0(A)$ 是乘 $m$。长正合列的相关部分为

$$
0\longrightarrow H_1(B)\longrightarrow\mathbb Z
\xrightarrow{\times m}\mathbb Z\longrightarrow H_0(B)\longrightarrow0.
$$

于是 $H_1(B)=0$、$H_0(B)=\mathbb Z/m$。整体移位一次时，提升的元素对应不变，微分带上负号，所以对移位后的列计算得到 $H_2(C[1])\to H_1(A[1])$ 为乘 $-m$。一般移位 $k$ 时，这一连接态射在次数识别下整体乘 $(-1)^k$。

## 3.3 锥检测拟同构

**命题 3.3**　对锥的短正合列，连接态射在识别 $H_n(C[1])\cong H_{n-1}(C)$ 后等于 $H_{n-1}(f)$。所以 $\operatorname{Cone}(f)$ 无环当且仅当 $f$ 是拟同构。

**证明**　$C_{n-1}$ 的循环 $y$ 可提升为 $(0,y)$，它在锥中的微分是 $(f_{n-1}y,0)$，给出第一个结论。若锥无环，长正合列迫使每个 $H_{n-1}(f)$ 同时为单态射和满态射。若这些态射均为同构，由同一正合列可知 $D$ 的同调到锥的同调为零，锥的同调到 $C[1]$ 的同调也为零。后一个箭头的核因而同时为全对象和零对象，锥无环。证毕。

**命题 3.4**　对逐次短正合列 $0\to A\xrightarrow{i}B\xrightarrow{p}C\to0$，链映射 $\operatorname{Cone}(i)\to C$ 由 $(b,a)\mapsto p b$ 给出，是拟同构。

**证明**　该映射逐次满射，逐次核由 $(x,y)\mapsto(i x,y)$ 识别为 $\operatorname{Cone}(1_A)$，且两者的微分相容。对 $\operatorname{Cone}(1_A)$ 取同伦 $h_n(x,y)=(0,x)$。由于 $dh(x,y)=(x,-dx)$、$hd(x,y)=(0,dx+y)$，得到 $dh+hd=1$，故核无环。定理 3.2 给出所求。证毕。

短正合列与映射锥因此有同一个商对象模型，二者的比较在同调上可由一个具体的链映射完成。

## 练习

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ha-cone-1">

**练习 3.1**　取集中在次数零的整数模之间的乘六映射。写出它的锥的两项与微分，并由长正合列核对每次同调。

</div>

<div data-mb-exercise="ha-cone-2">

**练习 3.2**　对链映射 $f:C\to D$ 与 $g:C\to D$，设 $f-g=dh+hd$。证明 $(x,y)\mapsto (x+h_{n-1}y,y)$ 给出从 $\operatorname{Cone}(f)$ 到 $\operatorname{Cone}(g)$ 的链同构。

</div>

<div data-mb-exercise="ha-cone-3">

**练习 3.3**　设 $S$ 是 $\mathbb Z/2$ 集中在次数零的复形，$P(2)$ 是第二章的两项复形。给出拟同构 $P(2)\to S$，并写出其锥的各项与同调。

</div>
