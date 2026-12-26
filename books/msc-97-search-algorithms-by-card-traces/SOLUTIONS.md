# 习题解答

## 第一章

<div data-mb-solution="card-search-01-trace-answer" data-mb-for="card-search-01-trace">

**1.1** 寻找 $3$ 时，进入循环的游标为 $0$，首元素 $3$ 相等，立即返回索引零，只比较一次。寻找 $8$ 时依次读到索引 $0,1,2,3$ 的 $3,5,3,8$，前三次不等，第四次相等并返回索引 $3$，共比较四次。

</div>

<div data-mb-solution="card-search-01-missing-answer" data-mb-for="card-search-01-missing">

**1.2** 进入循环的游标值为 $0,1,2$，依次读到 $2,4,6$，均不等于 $5$。之后游标为 $3=n$，循环退出，返回 $-1$。空列表初始游标 $0=n$，循环不进入，因此不访问任何元素。

</div>

<div data-mb-solution="card-search-01-bug-answer" data-mb-for="card-search-01-bug">

**1.3** 最短非空表可仅有一项，例如 $a=(7)$、目标 $7$。初始 $i=0,n-1=0$，错误条件为 $0<0$（假），函数直接返回 $-1$；正确答案是索引 $0$。唯一合法索引就是最后位置，被该错误条件跳过。

</div>

<div data-mb-solution="card-search-01-return-index-answer" data-mb-for="card-search-01-return-index">

**1.4** 第一匹配元素值为 $9$，其索引为 $0$；两种返回语义不同。匹配失败时本函数返回特殊值 $-1$，不在约定的合法索引 $0,\ldots,n-1$ 内；在 Python 中若错误地用它访问非空列表，会访问最后一个元素，不表示失败位置真的有一张卡。只有先核对返回值是否为 $-1$，再访问合法索引才有意义。

</div>

<div data-mb-solution="card-search-01-all-answer" data-mb-for="card-search-01-all">

**1.5** 例如可写：

```python
def all_matches(a, t):
    r = []
    for i in range(len(a)):
        if a[i] == t:
            r.append(i)
    return r
```

每次进入循环时，列表 r 恰好记录了所有索引小于 i 且值等于 t 的索引，按索引递增排序。初始化时无已处理元素，空表正确；本轮若相等就加入当前索引，否则不加入，故性质保持。有限循环完成后已处理全部索引，输出便是要求的所有匹配。对 $(1,3,1,1)$ 查找 $1$，依次把索引 $0,2,3$ 加入，输出 $[0,2,3]$。

</div>

## 第二章

<div data-mb-solution="card-search-02-trace-answer" data-mb-for="card-search-02-trace">

**2.1** 各轮为：

| $i$ | $j$ | 比较 | 输出/移动 |
| ---: | ---: | --- | --- |
| $0$ | $0$ | $1<2$ | $i$ 右移 |
| $1$ | $0$ | $2=2$ | 输出 $2$，均右移 |
| $2$ | $1$ | $2=2$ | 输出 $2$，均右移 |
| $3$ | $2$ | $4>3$ | $j$ 右移 |
| $3$ | $3$ | $4=4$ | 输出 $4$，均右移 |

到达 $i=j=4$ 后退出，输出 $[2,2,4]$，循环五次。

</div>

<div data-mb-solution="card-search-02-repeat-answer" data-mb-for="card-search-02-repeat">

**2.2** 第一表的 $2$ 数量为三，第二表为一，最小次数一，正确结果为 $[2]$。若相等时只右移第一游标，则三次进入循环时的游标分别为 $(0,0),(1,0),(2,0)$，每次都输出 $2$，返回 $[2,2,2]$。跟踪表的第二列游标 $j=0$ 从未移动，一张第二表的卡被错误重复使用。

</div>

<div data-mb-solution="card-search-02-unsorted-answer" data-mb-for="card-search-02-unsorted">

**2.3** 第一次比较 $4>1$ 使 $j$ 到一，第二次 $4>3$ 使 $j$ 到二，第二表耗尽，函数错误返回空表。真正的多重交集为 $[1,3]$。第一表不是非降排序的，因此“较小的第二表值不可能在第一表未处理后缀中找到”的舍弃理由失效。先排序后再运行该算法，可以满足原来的输入要求。

</div>

<div data-mb-solution="card-search-02-bound-answer" data-mb-for="card-search-02-bound">

**2.4** 取第一表为 $m-1$ 个 $0$ 再接一个 $2$，第二表为 $n$ 个 $1$。两个列表均非降。前 $m-1$ 次比较 $0<1$，消耗第一表的那些零；此后第一表当前位置一直是 $2$，后续 $n$ 次比较 $2>1$，依次消耗第二表所有元素并使循环结束。共执行 $(m-1)+n=m+n-1$ 次，达到上界。若 $m=1$，第一表没有任何零，直接执行后面 $n$ 次，仍然成立。

</div>

<div data-mb-solution="card-search-02-set-answer" data-mb-for="card-search-02-set">

**2.5** 先调用 sorted_common 获得列表 r，再进行如下扫描（not s 表示 s 是空列表）：

```python
def distinct_common(a, b):
    r = sorted_common(a, b)
    s = []
    for x in r:
        if not s or s[-1] != x:
            s.append(x)
    return s
```

r 已按非降排列，每个值出现的所有位置构成一段连续区间。第一次看到该值时 s 为空或最后一个值不同，会将其加入；之后同一个值连续出现时，则不加入。每个 r 中出现的值只在第一次被加入，输出正好是共同值的普通集合的有序表示。给定算例 r 为 $[1,1,5]$，删除连续重复项后 s 为 $[1,5]$。若 r 未排序，相同值可能被其他值隔开，上述只核对最后一项的方法就可能重复加入值。

</div>
