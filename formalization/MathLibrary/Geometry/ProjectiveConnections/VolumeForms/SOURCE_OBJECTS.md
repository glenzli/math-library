# #h-92357f588c091456 射影联络在顶次形式上诱导的差

习题 #h-a87aa9323f87ddcc（射影联络在顶次形式上诱导的差）：**1.5　同一份体积形式的限制。** 设 $\nabla,\widehat\nabla$ 射影等价，$\mu$ 是一个处处非零的 $n$ 形式。用联络对 $n$ 形式的乘积法则证明
$(\widehat\nabla_X-\nabla_X)\mu=-(n+1)\alpha(X)\mu$。由此判断两联络都使同一份 $\mu$ 平行时，它们之间还能否有非零的差张量。

解答 #h-4cbe087052e527b7（对应 @h-a87aa9323f87ddcc）：**1.5　同一份体积形式的限制。** 对 $n$ 形式的协变导数，差值为
$$
\bigl((\widehat\nabla_X-\nabla_X)\mu\bigr)(Y_1,\ldots,Y_n)
=-\sum_i\mu(Y_1,\ldots,A(X,Y_i),\ldots,Y_n).
$$
在一个基 $(e_i)$ 上评价右侧。若把 $A(X,e_i)$ 写成基的线性组合，除 $e_i$ 分量以外都会产生重复的参数，因交替性消失。因此这个和是 $-\operatorname{tr}(A(X,\cdot))\mu(e_1,\ldots,e_n)$。引理 1.1 给迹为 $(n+1)\alpha(X)$，所以得到所求公式。若两联络都使 $\mu$ 平行，则处处有 $\alpha(X)=0$，故差张量为零。
