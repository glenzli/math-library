# #h-9f228221c4bbe990 两开覆盖的增广 Čech 复形

练习 #h-ef55d1168f344092（8.1）　设阿贝尔群层 $F$ 定义在拓扑空间 $X$ 上，开集 $V,W$ 的并是 $U$。增广复形为

$$
0\longrightarrow F(U)\longrightarrow F(V)\oplus F(W)
\xrightarrow{(s,t)\mapsto t|_{V\cap W}-s|_{V\cap W}}F(V\cap W)\longrightarrow 0.
$$

增广箭头逐项限制。两次限制到交集的复合相同，因而两箭头的复合为零。唯一粘合使增广箭头单射，并使它的像等于差映射的核。若 $F$ 松弛，给定 $r\in F(V\cap W)$，沿 $V\cap W\subseteq W$ 延拓为 $t\in F(W)$，则 $(0,t)$ 映为 $r$。此时增广复形在每个次数正合。
