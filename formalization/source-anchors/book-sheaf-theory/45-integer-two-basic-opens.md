# #h-0d77cfb389bd0187 整数谱的两个基本开集

练习 #h-8b144385afb20065（10.1）　$2$ 与 $3$ 生成单位理想，因而 $D(2)$ 和 $D(3)$ 覆盖 $\operatorname{Spec}\mathbb Z$，交为 $D(6)$。增广 Čech 复形为

$$
0\longrightarrow\mathbb Z\longrightarrow\mathbb Z[1/2]\oplus\mathbb Z[1/3]
\xrightarrow{(a,b)\mapsto b-a}\mathbb Z[1/6]\longrightarrow0.
$$

若 $a=r/2^s$ 和 $b=w/3^t$ 在交上同值，则 $r3^t=w2^s$。取整数 $x,y$ 满足 $x2^s+y3^t=1$，可直接验证整数 $rx+wy$ 在两环中的像就是 $a,b$。对角映射单射，因此前两项正合。

对交上的分式 $r/(2^s3^t)$，同一 Bézout 等式给出原像 $(-ry/2^s,rx/3^t)$。交上每个元素都可取分母 $6^k=2^k3^k$，所以末箭头满射。
