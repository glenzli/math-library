# #h-765e703d7414e72e 原子部分输运的代价、上界和三端等式

命题 #h-a96664b2635eb02d（部分配对代价）：令
$$
T=\sum_{i=1}^p a_i[x_i]-\sum_{j=1}^q b_j[y_j],\quad
A=\sum_i a_i,\quad B=\sum_j b_j ,
\qquad a_i,b_j\ge0.
$$
两份正点质量列表可有重合位置；不要求一开始已经做了 Jordan 分解。一个**部分配对**是非负数表 $z_{ij}$，各行和不超过 $a_i$，各列和不超过 $b_j$。定义它的代价
$$
C_\lambda(z)
=A+B-2\sum_{i,j}z_{ij}
+\lambda\sum_{i,j}|x_i-y_j|\,z_{ij}.
\tag{34.2}
$$

命题 #h-7bc197cda8b553a3（配对给出的上界）：有 $\mathcal F_\lambda(T)\le C_\lambda(z)$ 对每个部分配对成立。

定理 #h-c69e76aef22dad3d（原子部分输运公式）：对上述原子流，
$$
\mathcal F_\lambda(T)
=\min_z C_\lambda(z)
=\sup_{\substack{|\varphi|\le1\\\operatorname{Lip}(\varphi)\le\lambda}}
\left(\sum_i a_i\varphi(x_i)-\sum_j b_j\varphi(y_j)\right).
\tag{34.3}
$$
这里右边可取定义在整个 $\mathbb R^d$ 的 Lipschitz 函数；配对最小值和测试函数最大值均可达到。
