# 第七章　Tor 与平坦分解

把整数模的单射 $\mathbb Z\xrightarrow{\times m}\mathbb Z$ 与 $\mathbb Z/n$ 张量，所得仍是乘 $m$，却可能出现一个新核。例如 $m=n=2$ 时，这个箭头变成零映射。若将原单射和余核一起看成自由分解，新核就是张量后的一次同调。还可以把分解改放在张量的另一边，逐次相加的双复形说明为什么两次计算得到同一个对象。

## 7.1 张量在哪一边取分解

设 $R$ 为含幺环，$M$ 为右 $R$-模，$N$ 为左 $R$-模。张量 $M\otimes_R N$ 是阿贝尔群。给定 $N'\xrightarrow{j}N\xrightarrow{q}N''\to0$，有 $N''=N/j(N')$。令 $J$ 为 $M\otimes_R N$ 中由所有 $x\otimes j(y)$ 生成的子群。将 $(x,[z])$ 送到 $[x\otimes z]$ 给出到 $(M\otimes_R N)/J$ 的平衡映射，它对代表元的选择无关，因为增加 $j(y)$ 只增加一个属于 $J$ 的元素。它诱导的张量映射与 $1_M\otimes q$ 诱导的商映射在纯张量的生成元上互为逆。故 $M\otimes_R N''$ 正是 $1_M\otimes j$ 的余核。对右模变量作同样的商构造，张量在两个变量分别右正合。右模 $M$ 为平坦，若 $M\otimes_R-$ 正合。左模 $N$ 的平坦性由 $-\otimes_R N$ 正合定义。

自由右模与左模均平坦。以自由右模为例，取张量后得到按基编标的直和，有限支撑保证正合性逐坐标验证。直和项亦平坦，因为张量保持直和，且直和中的分量可用包含与投影取出。故投射模平坦。

**定义 7.1（Tor）**　取左模投射分解 $P_\bullet\to N$，设

$$
\operatorname{Tor}^R_j(M,N)=H_j(M\otimes_R P_\bullet),\qquad j\ge0.
$$

第五章给出选择无关性、双变量共变性以及 $\operatorname{Tor}_0^R(M,N)\cong M\otimes_R N$。对应右模变量，有另一个候选 $H_j(Q_\bullet\otimes_R N)$，其中 $Q\to M$ 是右模投射分解。

## 7.2 沿有限对角线比较

设 $D_{p,q}$ 是第一象限的阿贝尔群双复形，横微分 $a:D_{p,q}\to D_{p-1,q}$，纵微分 $b:D_{p,q}\to D_{p,q-1}$，满足 $a^2=b^2=0$、$ab=ba$。约定负指标项为零。总复形定义为

$$
(\operatorname{Tot}D)_n=\bigoplus_{p+q=n}D_{p,q},
\qquad d|_{D_{p,q}}=a+(-1)^p b.
$$

混合项在 $d^2$ 中符号相反，所以平方为零。此处每条对角线有有限个项。

**引理 7.2（逐行增广）**　若每行可增广到一个复形的项 $E_q$，得到正合的 $\cdots\to D_{1,q}\to D_{0,q}\xrightarrow{\epsilon}E_q\to0$，纵微分与增广交换，则总复形到 $E_\bullet$ 的增广是拟同构。

**证明**　把 $E_q$ 放到列 $p=-1$，纵微分取 $-d^E$，横微分从列零过去取 $\epsilon$。扩充总复形 $T$ 的微分仍平方为零，因为 $d^E\epsilon=\epsilon b$。任给 $T$ 中一个 $n$ 次循环，取其中最高的非零行 $q$。该行的分量被横微分消去，因为上一行为空。若它在列 $-1$，则横微分已经为零。由增广行的正合性，此分量等于右边相邻项中某个元素的横微分。用该元素的总边界从循环中减去它，新增项只会出现在低一行。重复此步，行指标有限下降到零以下，故原循环是边界。$T$ 无环。

现在有短正合复形列 $0\to E[-1]\to T\to\operatorname{Tot}D\to0$。第三章的连接态射在次数 $n$ 给出 $H_n(\operatorname{Tot}D)\to H_n(E)$，公式就是在列零作增广。因为 $T$ 无环，这个态射是同构。证毕。

同一引理可以按列使用。交换 $p,q$ 后，在 $D_{p,q}$ 上乘 $(-1)^{pq}$ 给出两种总微分之间的链同构。对 $a$，两边符号分别相差 $(-1)^{(p-1)q}$ 和 $(-1)^{pq+q}$，二者相等。对 $b$，旧总微分的符号与变换合成后为 $(-1)^{p+p(q-1)}=(-1)^{pq}$，也与新总微分相符。换向的增广在边缘坐标为零处不受变号影响。

## 7.3 Tor 的平衡性与平坦分解

**定理 7.3（平衡性）**　若 $Q_\bullet\to M$ 与 $P_\bullet\to N$ 分别是右、左模的投射分解，则自然地

$$
H_j(M\otimes_R P_\bullet)\cong
H_j(Q_\bullet\otimes_R N).
$$

在上述任一计算中，可将所用投射分解换为正合的平坦增广分解。

**证明**　取 $D_{p,q}=Q_p\otimes_R P_q$。由于每个 $P_q$ 平坦，横行增广到 $M\otimes_R P_q$ 后正合。由于每个 $Q_p$ 平坦，纵列增广到 $Q_p\otimes_R N$ 后正合。引理 7.2 在两个方向给出

$$
M\otimes_R P_\bullet
\longleftarrow\operatorname{Tot}(Q_\bullet\otimes_R P_\bullet)
\longrightarrow Q_\bullet\otimes_R N
$$

两条拟同构。左箭头在 $p=0$ 上用 $Q_0\to M$，右箭头在 $q=0$ 上用 $P_0\to N$，其余分量送到零。因为交换总复形的符号 $(-1)^{pq}$ 在这两个边缘均为 $1$，右增广无需额外变号。

给定 $(u,v):(M,N)\to(\overline M,\overline N)$，选比较提升 $U:Q\to\overline Q$、$V:P\to\overline P$。分量 $U_p\otimes V_q$ 与横、纵微分分别交换，故给出总复形映射；与两端增广复合分别给出 $u\otimes V$ 与 $U\otimes v$。这两个方块在同调上交换。若更换 $U$ 或 $V$，两端的同调映射不变，因为各提升链同伦且固定另一端的张量函子保持链同伦。中间比较在同调上也由任一个增广同构确定。取 $u,v$ 为恒等并在两边用不同模型，得到平衡同构与比较同构相容。

若把 $P$ 换为一份正合的平坦分解，逐行正合仍由其分量平坦性得到，逐列正合仍由 $Q$ 的平坦性得到。用这个总复形和投射模型的总复形都比较到 $Q_\bullet\otimes_RN$，即可计算同一个 Tor。右边使用平坦分解时交换横纵。证毕。

**推论 7.4**　对任意一个变量的短正合列，有自然的 Tor 长正合列。例如 $0\to M'\to M\to M''\to0$ 给出

$$
\cdots\to\operatorname{Tor}^R_1(M',N)\to\operatorname{Tor}^R_1(M,N)
\to\operatorname{Tor}^R_1(M'',N)\to M'\otimes_RN
\to M\otimes_RN\to M''\otimes_RN\to0.
$$

**证明**　固定 $P_\bullet\to N$ 时，每个 $P_q$ 平坦，所以原短正合列与 $P_q$ 张量后短正合。对所得复形短正合列应用第三章定理 3.2。对于左模变量的短正合列，固定右模分解并用定理 7.3 识别同调。证毕。

特别地，$N$ 平坦当且仅当 $\operatorname{Tor}^R_1(M,N)=0$ 对所有右模 $M$ 成立。若 $N$ 平坦，用只在零次有 $N$ 的平坦分解计算即得消失。若一次 Tor 全部为零，推论 7.4 使每个张量后的左端箭头为单射。结合右正合性便得平坦。

## 7.4 张量后的两个具体核

在整数模上用 $P(m)$ 计算与 $\mathbb Z/n$ 的张量，得到两项复形 $\mathbb Z/n\xrightarrow{\times m}\mathbb Z/n$。设 $g=\gcd(m,n)$，其中 $m,n\ge2$，则一次同调是由 $[n/g]_n$ 生成的阶 $g$ 群。零次同调为该箭头的余核，同构于 $\mathbb Z/g$。所以 $\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/n,\mathbb Z/m)\cong\mathbb Z/g$，高于一次的 Tor 为零。

可在双复形里看清两种坐标的对应。取右模 $\mathbb Z/n$ 的分解为乘 $n$，左模 $\mathbb Z/m$ 的分解为乘 $m$。令 $u,v$ 分别是 $D_{1,0},D_{0,1}$ 的标准生成元，令 $w$ 生成 $D_{0,0}$。于是 $du=nw$、$dv=mw$，一次循环由 $c=(n/g)v-(m/g)u$ 生成。$D_{1,1}$ 的标准生成元的微分为 $nv-mu=gc$。往 $M\otimes_RP_\bullet$ 增广时 $u$ 消失而 $v$ 留下，故 $[c]$ 映到 $[n/g]_n$。往 $Q_\bullet\otimes_RN$ 增广时 $v$ 消失，故它映到 $[-m/g]_m$。这个负号来自总微分在列一的纵分量。

设 $R=k[t]$，其中 $k$ 为域，计算 $R/(t^a)$ 与 $R/(t^b)$ 的张量，$a,b\ge1$。对第一项取 $R\xrightarrow{\times t^a} R$ 的两项分解，乘 $t^a$ 单射因为 $k[t]$ 是整环。与 $R/(t^b)$ 张量后，一次同调是理想

$$
(t^{\max(0,b-a)})/(t^b)\subset R/(t^b).
$$

事实上，一个类乘 $t^a$ 后为零恰在其代表可被 $t^{\max(0,b-a)}$ 整除时成立。这个理想由 $t^{\max(0,b-a)}$ 的类生成，湮没理想为 $(t^{\min(a,b)})$。所以一次 Tor 与零次张量均同构于 $R/(t^{\min(a,b)})$。这里出现了一次 Tor 的正合修正项，但二次以上仍消失，因为分解只有两项。

**例 7.1（连接像就是张量出现的新核）**　固定左模 $N=\mathbb Z/n$，对右模短正合列 $0\to\mathbb Z\xrightarrow{\times n}\mathbb Z\to\mathbb Z/n\to0$ 应用推论 7.4。用左模分解 $\mathbb Z\xrightarrow{\times n}\mathbb Z$，右端复形的一次循环 $[1]_n$ 可提升为中间复形的一次元素 $1$。微分将它送到零次的 $n$，这正是左箭头在 $1$ 上的值。因此连接箭头

$$
\operatorname{Tor}_1^{\mathbb Z}(\mathbb Z/n,N)
\longrightarrow\mathbb Z\otimes_{\mathbb Z} N
$$

送 $[1]_n$ 到 $[1]_n$。下一个箭头在 $N$ 上乘 $n$，所以它的核是全部 $N$，正好由这一连接像给出。这里使用的坐标是固定左模分解所得的坐标，若改用右模分解，则按前面两个增广的比较转换生成元。

## 练习

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ha-tor-1">

**练习 7.1**　分别在左右变量分解，计算 $\operatorname{Tor}^{\mathbb Z}_1(\mathbb Z/6,\mathbb Z/4)$，并写出两个算法中次数一的循环子群。

</div>

<div data-mb-exercise="ha-tor-2">

**练习 7.2**　设 $R=k[t]$，$N=R/(t^b)$。从 $0\to R\xrightarrow{\times t^a}R\to R/(t^a)\to0$ 的 Tor 长正合列，写出 $\operatorname{Tor}^R_1(R/(t^a),N)\to N$ 的像，并说明 $N$ 在 $b\ge1$ 时是否平坦。

</div>

<div data-mb-exercise="ha-tor-3">

**练习 7.3**　设 $M$ 是无挠阿贝尔群。直接用整数模 $\mathbb Z/m$ 的两项分解证明 $\operatorname{Tor}^{\mathbb Z}_1(M,\mathbb Z/m)=0$，再将上一节的判据用于证明 $\mathbb Z/m$ 在 $m\ge2$ 时不是平坦模。

</div>
