# #h-5865fdc05228f051 相对奇异链与连接同态

## #h-bb2e433dbf23d59b 相对链复形与空间对

给定子空间 $A\subseteq X$，包含诱导 $C_n(A)\subseteq C_n(X)$，因为 $A$ 中的奇异单纯形正是 $X$ 中像包含于 $A$ 的那些单纯形。取逐次商

$$
C_n(X,A)=C_n(X)/C_n(A).
$$

边界送 $C_n(A)$ 到 $C_{n-1}(A)$，故在商上诱导边界。其同调记作 $H_n(X,A)$。相对闭链可由 $\partial c\in C_{n-1}(A)$ 的链 $c\in C_n(X)$ 代表。映射对 $f:(X,A)\to(Y,B)$ 是满足 $f(A)\subseteq B$ 的连续映射，因而对商复形诱导链映射。

## #h-0c14e50c8a91d25b 命题 6.1 链复形短正合列的连接同态

**命题 6.1（链复形短正合列的连接同态）**　设链复形有逐次短正合列

$$
0\longrightarrow L_\bullet\xrightarrow{i}M_\bullet\xrightarrow{p}N_\bullet\longrightarrow0.
$$

有自然的长正合列

$$
\cdots\longrightarrow H_n(L)\xrightarrow{i_*}H_n(M)
\xrightarrow{p_*}H_n(N)\xrightarrow{\partial_*}H_{n-1}(L)\longrightarrow\cdots.
$$

**证明**　对闭链 $z\in N_n$ 选提升 $b\in M_n$，因为 $p(db)=dz=0$，存在唯一 $a\in L_{n-1}$ 使 $i(a)=db$。由 $i(da)=d^2b=0$ 和 $i$ 单射，$a$ 是闭链。另一提升与 $b$ 之差为 $i(l)$，只使 $a$ 改变一个边界 $dl$。若把 $z$ 改成 $z+dy$，提升可取 $b+d\tilde y$，不改变 $db$。这定义 $\partial_*[z]=[a]$，并且对短正合列间保持映射的链映射，可将所选提升直接映过去，故具有自然性。

检查三个位置。若 $b$ 为闭链，$\partial_*p_*[b]=0$；若 $\partial_*[z]=0$，写 $a=dl$，则 $b-i(l)$ 闭且提升 $z$。若 $i_*[a]=0$，写 $i(a)=db$，则 $p(b)$ 闭且 $\partial_*[p(b)]=[a]$；反方向由 $i(a)=db$ 即得。若 $p_*[b]=0$，写 $p(b)=dy$ 并选 $y$ 的提升 $\tilde y$，则 $b-d\tilde y=i(a)$ 且 $a$ 闭；反方向由 $pi=0$ 即得。这是所有次序上的正合性。
